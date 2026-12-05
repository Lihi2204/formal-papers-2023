module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Papers.arxiv_2309_00204.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Fourier.LaplacianSymbol
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linearisation of the Reaction--Diffusion PDE and Spectral Stability of Constant Solutions

This module formalizes the Section 2.4 introduction and Section 2.4.1 of Miller, Tam, Marangell,
Wechselberger, and Bradshaw-Hajek, *Analytic shock-fronted solutions to a reaction--diffusion
equation with negative diffusivity* (`arXiv:2309.00204v1`), under standard Lean axioms.

## Main declarations

* `rde_linearisation_gateaux`: Gateaux derivative of the nonlinear reaction--diffusion operator
  `u ↦ (D(u) u_x)_x + R(u)` about a `C²` base profile `ū` in direction `p`, recovering
  `L(ū) p = (D(ū) p)_{xx} + R'(ū) p`.
* `quadReactionDeriv`, `hasDerivAt_quadR_of_ne_zero`, `quadReactionDeriv_zero`,
  `quadReactionDeriv_zero_neg`, `quadReactionDeriv_one`, `quadReactionDeriv_one_neg_iff`,
  `quadReactionDeriv_one_eq_zero_iff`, `quadReactionDeriv_one_pos_iff`: exact reaction derivative
  `R'(u)` and its sign classification at the constant states `u = 0` and `u = 1`.
* `constSymbol`, `constLinOp`, `isSelfAdjoint_constLinOp`, `constLinOp_spectrum_eq`,
  `constLinOp_spectrum_eq_ofReal_Iic`: the unbounded self-adjoint constant-coefficient linearised
  operator `D₀ ∂_{xx} + R'₀` on `L²(ℝ; ℂ)` via Plancherel unitary conjugation and its exact
  spectrum `{(-α² D₀ + R'₀ : ℂ) | α ∈ ℝ} = (-∞, R'₀]`.
* `schwartz_mem_constLinOp_domain`, `constLinOp_schwartz_apply`: compatibility of `constLinOp`
  with the classical differential operator `D₀ Δ p + R'₀ p` on Schwartz functions `𝓢(ℝ, ℂ)`.
* `constLinOp_zero_spectrally_stable`, `constLinOp_one_spectrally_stable_iff`,
  `constLinOp_one_zero_mem_spectrum`, `constLinOp_one_unstable_long_wavelength`: spectral
  stability of `u = 0`, stability/instability dichotomy for `u = 1` at `a + b = 1`, and the
  long-wavelength instability band for `a + b > 1`.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v1`):
  - Section 2.4 intro: eq. `equation:linearised`.
  - Section 2.4.1 (`subsubsection:Stabillity_constant`): eqs. `equation:linear_const`,
    `equation:constant_lambda_condition_0`, `equation:reaction_derivative`,
    `equation:reaction_derivative_at_zero`, `equation:reaction_derivative_at_one`.

## Formalization Notes

None in these sections.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform Laplacian SchwartzMap

namespace Papers.arxiv_2309_00204

/-! ### Gateaux Linearisation of the Reaction--Diffusion Operator -/

/-- **Gateaux linearisation**: for `D` twice continuously differentiable at `ū(x)`, `R`
differentiable at `ū(x)`, and `ū, p` twice continuously differentiable at `x`, the Gateaux
derivative of `u ↦ (D(u) u_x)_x + R(u)` at `ū` in direction `p` equals
`(D(ū) p)_{xx} + R'(ū) p`. -/
theorem rde_linearisation_gateaux {D R uBar p : ℝ → ℝ} {x : ℝ}
    (hD : ContDiffAt ℝ 2 D (uBar x)) (hR : DifferentiableAt ℝ R (uBar x))
    (hu : ContDiffAt ℝ 2 uBar x) (hp : ContDiffAt ℝ 2 p x) :
    HasDerivAt
      (fun ε ↦ deriv (fun y ↦ D (uBar y + ε * p y) * deriv (fun s ↦ uBar s + ε * p s) y) x +
        R (uBar x + ε * p x))
      (deriv (deriv (fun y ↦ D (uBar y) * p y)) x + deriv R (uBar x) * p x) 0 := by
  -- Extract pointwise and neighborhood differentiability from `ContDiffAt ℝ 2`.
  have hD_ev : ∀ᶠ z in 𝓝 (uBar x), DifferentiableAt ℝ D z := by
    filter_upwards [hD.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with z hz
    exact hz.differentiableAt (by decide)
  have hD'_at : DifferentiableAt ℝ (deriv D) (uBar x) :=
    (hD.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ uBar y := by
    filter_upwards [hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    exact hy.differentiableAt (by decide)
  have hp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y := by
    filter_upwards [hp.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    exact hy.differentiableAt (by decide)
  have hu'_at : DifferentiableAt ℝ (deriv uBar) x :=
    (hu.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hp'_at : DifferentiableAt ℝ (deriv p) x :=
    (hp.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  -- For all `ε` near `0`, expand `deriv (fun y ↦ D(u_ε y) * u_ε'(y)) x`.
  have h_eps_cont : Continuous (fun ε : ℝ ↦ uBar x + ε * p x) := by fun_prop
  have h0 : uBar x + (0 : ℝ) * p x = uBar x := by ring
  have hD_eps_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ D (uBar x + ε * p x) :=
    h_eps_cont.continuousAt.eventually (by dsimp only; rwa [h0])
  have hspatial_ev :
      (fun ε ↦ deriv (fun y ↦ D (uBar y + ε * p y) * deriv (fun s ↦ uBar s + ε * p s) y) x) =ᶠ[𝓝 0]
      fun ε ↦ deriv D (uBar x + ε * p x) * (deriv uBar x + ε * deriv p x) ^ 2 +
        D (uBar x + ε * p x) * (deriv (deriv uBar) x + ε * deriv (deriv p) x) := by
    filter_upwards [hD_eps_ev] with ε hDε
    have hdu_ev : deriv (fun s ↦ uBar s + ε * p s) =ᶠ[𝓝 x]
        fun y ↦ deriv uBar y + ε * deriv p y := by
      filter_upwards [hu_ev, hp_ev] with y huy hpy
      exact (huy.hasDerivAt.add (hpy.hasDerivAt.const_mul ε)).deriv
    have hdu_x : deriv (fun s ↦ uBar s + ε * p s) x = deriv uBar x + ε * deriv p x :=
      hdu_ev.self_of_nhds
    have hcomp : HasDerivAt (fun y ↦ D (uBar y + ε * p y))
        (deriv D (uBar x + ε * p x) * (deriv uBar x + ε * deriv p x)) x :=
      hDε.hasDerivAt.comp x (hu_ev.self_of_nhds.hasDerivAt.add
        (hp_ev.self_of_nhds.hasDerivAt.const_mul ε))
    have hddu : HasDerivAt (deriv (fun s ↦ uBar s + ε * p s))
        (deriv (deriv uBar) x + ε * deriv (deriv p) x) x :=
      (hu'_at.hasDerivAt.add (hp'_at.hasDerivAt.const_mul ε)).congr_of_eventuallyEq hdu_ev
    have hprod : HasDerivAt
        (fun y ↦ D (uBar y + ε * p y) * deriv (fun s ↦ uBar s + ε * p s) y)
        (deriv D (uBar x + ε * p x) * (deriv uBar x + ε * deriv p x) *
            deriv (fun s ↦ uBar s + ε * p s) x +
          D (uBar x + ε * p x) * (deriv (deriv uBar) x + ε * deriv (deriv p) x)) x :=
      (hcomp.mul hddu).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hprod.deriv, hdu_x]
    ring
  -- Differentiate the expanded spatial term with respect to `ε` at `0`.
  have hlin_u : HasDerivAt (fun ε : ℝ ↦ uBar x + ε * p x) (p x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p x)).const_add (uBar x)
  have hlin_u' : HasDerivAt (fun ε : ℝ ↦ deriv uBar x + ε * deriv p x) (deriv p x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv p x)).const_add (deriv uBar x)
  have hlin_u'' : HasDerivAt (fun ε : ℝ ↦ deriv (deriv uBar) x + ε * deriv (deriv p) x)
      (deriv (deriv p) x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv (deriv p) x)).const_add
      (deriv (deriv uBar) x)
  have hterm1 : HasDerivAt
      (fun ε ↦ deriv D (uBar x + ε * p x) * (deriv uBar x + ε * deriv p x) ^ 2)
      ((deriv (deriv D) (uBar x) * p x) * (deriv uBar x) ^ 2 +
        deriv D (uBar x) * (2 * deriv uBar x * deriv p x)) 0 := by
    have ha : HasDerivAt (fun ε ↦ deriv D (uBar x + ε * p x))
        (deriv (deriv D) (uBar x) * p x) 0 :=
      (((by rw [h0]; exact hD'_at.hasDerivAt :
          HasDerivAt (deriv D) (deriv (deriv D) (uBar x)) (uBar x + 0 * p x)).comp
        (0 : ℝ) hlin_u).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
    have hb : HasDerivAt (fun ε ↦ (deriv uBar x + ε * deriv p x) ^ 2)
        (2 * deriv uBar x * deriv p x) 0 :=
      (hlin_u'.pow 2).congr_deriv (by ring)
    exact ((ha.mul hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [zero_mul, add_zero])
  have hterm2 : HasDerivAt
      (fun ε ↦ D (uBar x + ε * p x) * (deriv (deriv uBar) x + ε * deriv (deriv p) x))
      ((deriv D (uBar x) * p x) * deriv (deriv uBar) x + D (uBar x) * deriv (deriv p) x) 0 := by
    have ha : HasDerivAt (fun ε ↦ D (uBar x + ε * p x)) (deriv D (uBar x) * p x) 0 :=
      (((by rw [h0]; exact hD_ev.self_of_nhds.hasDerivAt :
          HasDerivAt D (deriv D (uBar x)) (uBar x + 0 * p x)).comp
        (0 : ℝ) hlin_u).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
    exact ((ha.mul hlin_u'').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [zero_mul, add_zero])
  have hspatial_deriv : HasDerivAt
      (fun ε ↦ deriv (fun y ↦ D (uBar y + ε * p y) * deriv (fun s ↦ uBar s + ε * p s) y) x)
      (((deriv (deriv D) (uBar x) * p x) * (deriv uBar x) ^ 2 +
        deriv D (uBar x) * (2 * deriv uBar x * deriv p x)) +
       ((deriv D (uBar x) * p x) * deriv (deriv uBar) x + D (uBar x) * deriv (deriv p) x)) 0 :=
    (hterm1.add hterm2).congr_of_eventuallyEq hspatial_ev
  -- Compute `(D(uBar) p)_{xx}` directly and match the two expressions.
  have hDp_ev : deriv (fun y ↦ D (uBar y) * p y) =ᶠ[𝓝 x]
      fun y ↦ deriv D (uBar y) * deriv uBar y * p y + D (uBar y) * deriv p y := by
    have hDu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ D (uBar y) :=
      hu_ev.self_of_nhds.continuousAt.eventually hD_ev
    filter_upwards [hu_ev, hp_ev, hDu_ev] with y huy hpy hDuy
    exact ((hDuy.hasDerivAt.comp y huy.hasDerivAt).mul hpy.hasDerivAt).deriv
  have hDp_d2 : HasDerivAt (deriv (fun y ↦ D (uBar y) * p y))
      (((deriv (deriv D) (uBar x) * deriv uBar x * deriv uBar x +
          deriv D (uBar x) * deriv (deriv uBar) x) * p x +
        deriv D (uBar x) * deriv uBar x * deriv p x) +
       (deriv D (uBar x) * deriv uBar x * deriv p x + D (uBar x) * deriv (deriv p) x)) x := by
    have h1 : HasDerivAt (fun y ↦ deriv D (uBar y) * deriv uBar y)
        (deriv (deriv D) (uBar x) * deriv uBar x * deriv uBar x +
          deriv D (uBar x) * deriv (deriv uBar) x) x :=
      (hD'_at.hasDerivAt.comp x hu_ev.self_of_nhds.hasDerivAt).mul hu'_at.hasDerivAt
    have h2 : HasDerivAt (fun y ↦ deriv D (uBar y) * deriv uBar y * p y)
        ((deriv (deriv D) (uBar x) * deriv uBar x * deriv uBar x +
          deriv D (uBar x) * deriv (deriv uBar) x) * p x +
        deriv D (uBar x) * deriv uBar x * deriv p x) x :=
      h1.mul hp_ev.self_of_nhds.hasDerivAt
    have h3 : HasDerivAt (fun y ↦ D (uBar y) * deriv p y)
        (deriv D (uBar x) * deriv uBar x * deriv p x + D (uBar x) * deriv (deriv p) x) x :=
      (hD_ev.self_of_nhds.hasDerivAt.comp x hu_ev.self_of_nhds.hasDerivAt).mul hp'_at.hasDerivAt
    exact (h2.add h3).congr_of_eventuallyEq hDp_ev
  have hR_deriv : HasDerivAt (fun ε ↦ R (uBar x + ε * p x)) (deriv R (uBar x) * p x) 0 :=
    (((by rw [h0]; exact hR.hasDerivAt :
        HasDerivAt R (deriv R (uBar x)) (uBar x + 0 * p x)).comp
      (0 : ℝ) hlin_u).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
  refine (hspatial_deriv.add hR_deriv).congr_deriv ?_
  rw [hDp_d2.deriv]
  ring

/-! ### Reaction Derivative Formulas at Constant States -/

/-- Exact derivative formula `R'(u)` for the quadratic-diffusivity reaction term `quadR a b k`. -/
def quadReactionDeriv (a b k u : ℝ) : ℝ :=
  (-k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2) * quadPhi a b u +
    (k ^ 2 * quadD a b 0 / quadD a b u + -k ^ 2) * quadD a b u

theorem quadReactionDeriv_def (a b k u : ℝ) :
    quadReactionDeriv a b k u =
      (-k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2) * quadPhi a b u +
        (k ^ 2 * quadD a b 0 / quadD a b u + -k ^ 2) * quadD a b u := by
  rfl

/-- Wherever `D(u) ≠ 0`, `quadR a b k` is differentiable with derivative `quadReactionDeriv`. -/
theorem hasDerivAt_quadR_of_ne_zero {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    HasDerivAt (quadR a b k) (quadReactionDeriv a b k u) u := by
  have hfun : quadR a b k =
      fun s ↦ (k ^ 2 * quadD a b 0 / quadD a b s + -k ^ 2) * quadPhi a b s := by
    ext s; exact quadR_def a b k s
  rw [hfun]
  have hfac : HasDerivAt (fun s ↦ k ^ 2 * quadD a b 0 / quadD a b s + -k ^ 2)
      (-k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2) u := by
    have hdiv := ((hasDerivAt_const u (k ^ 2 * quadD a b 0)).div
      (hasDerivAt_quadD a b u) hDu).add_const (-k ^ 2)
    exact hdiv.congr_deriv (by ring)
  exact (hfac.mul (hasDerivAt_quadPhi a b u)).congr_deriv (by rw [quadReactionDeriv_def])

/-- Exact reaction derivative at `u = 0`: `R'(0) = (-k² D'(0) / D(0)) Φ(0)`. -/
theorem quadReactionDeriv_zero (a b k : ℝ) :
    quadReactionDeriv a b k 0 = (-k ^ 2 * quadDDeriv a b 0 / quadD a b 0) * quadPhi a b 0 := by
  rw [quadReactionDeriv_def]
  by_cases h0 : quadD a b 0 = 0
  · simp [h0]
  · field_simp; ring

/-- At `u = 0`, whenever `0 < a < b`, `k ≠ 0`, and `Φ(0) < 0`, the reaction derivative `R'(0)` is
strictly negative. -/
theorem quadReactionDeriv_zero_neg {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : k ≠ 0)
    (hPhi0 : quadPhi a b 0 < 0) :
    quadReactionDeriv a b k 0 < 0 := by
  rw [quadReactionDeriv_zero, quadDDeriv_def, quadD_zero]
  have hb : 0 < b := ha.trans hab
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hnum_pos : 0 < -k ^ 2 * (2 * 0 - (a + b)) := by nlinarith
  have hden_pos : 0 < a * b := mul_pos ha hb
  exact mul_neg_of_pos_of_neg (div_pos hnum_pos hden_pos) hPhi0

/-- Factored form of `R'(1) = k² D(1) (D(0) / D(1) - 1)`. -/
theorem quadReactionDeriv_one_factor (a b k : ℝ) :
    quadReactionDeriv a b k 1 = k ^ 2 * quadD a b 1 * (quadD a b 0 / quadD a b 1 - 1) := by
  rw [quadReactionDeriv_def, quadPhi_one, mul_zero, zero_add]
  ring

/-- Exact reaction derivative at `u = 1` (for `D(1) ≠ 0`):
`R'(1) = k² D(1) (D(0) / D(1) - 1) = -k² (1 - a - b)`. -/
theorem quadReactionDeriv_one {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) :
    quadReactionDeriv a b k 1 = k ^ 2 * quadD a b 1 * (quadD a b 0 / quadD a b 1 - 1) ∧
    quadReactionDeriv a b k 1 = -k ^ 2 * (1 - a - b) := by
  refine ⟨quadReactionDeriv_one_factor a b k, ?_⟩
  rw [quadReactionDeriv_one_factor]
  have hdiff : quadD a b 0 - quadD a b 1 = a + b - 1 := by
    rw [quadD_zero, quadD_one]; ring
  calc k ^ 2 * quadD a b 1 * (quadD a b 0 / quadD a b 1 - 1)
      = k ^ 2 * (quadD a b 0 - quadD a b 1) := by field_simp
    _ = -k ^ 2 * (1 - a - b) := by rw [hdiff]; ring

/-- For `D(1) ≠ 0` and `k ≠ 0`, `R'(1) < 0` if and only if `a + b < 1`. -/
theorem quadReactionDeriv_one_neg_iff {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (hk : k ≠ 0) :
    quadReactionDeriv a b k 1 < 0 ↔ a + b < 1 := by
  rw [(quadReactionDeriv_one hD1).2]
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  constructor <;> intro h <;> nlinarith

/-- For `D(1) ≠ 0` and `k ≠ 0`, `R'(1) = 0` if and only if `a + b = 1`. -/
theorem quadReactionDeriv_one_eq_zero_iff {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (hk : k ≠ 0) :
    quadReactionDeriv a b k 1 = 0 ↔ a + b = 1 := by
  rw [(quadReactionDeriv_one hD1).2]
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  constructor <;> intro h <;> nlinarith

/-- For `D(1) ≠ 0` and `k ≠ 0`, `R'(1) > 0` if and only if `1 < a + b`. -/
theorem quadReactionDeriv_one_pos_iff {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (hk : k ≠ 0) :
    0 < quadReactionDeriv a b k 1 ↔ 1 < a + b := by
  rw [(quadReactionDeriv_one hD1).2]
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  constructor <;> intro h <;> nlinarith

/-! ### Constant-Coefficient Linearised Operator on `L²(ℝ; ℂ)` and Exact Spectrum -/

/-- Fourier multiplier symbol `ξ ↦ -(2 π ξ)² D₀ + R'₀` of the constant-coefficient linearised
operator `D₀ ∂_{xx} + R'₀` on `L²(ℝ; ℂ)` (with spatial wavenumber `α = 2 π ξ`). -/
def constSymbol (D₀ R'₀ ξ : ℝ) : ℝ :=
  -(2 * Real.pi * ξ) ^ 2 * D₀ + R'₀

theorem constSymbol_def (D₀ R'₀ ξ : ℝ) :
    constSymbol D₀ R'₀ ξ = -(2 * Real.pi * ξ) ^ 2 * D₀ + R'₀ := by
  rfl

/-- Evaluating `constSymbol D₀ R'₀` at frequency `ξ = α / (2 π)` yields the dispersion relation
`-α² D₀ + R'₀`. -/
theorem constSymbol_wavenumber (D₀ R'₀ α : ℝ) :
    constSymbol D₀ R'₀ (α / (2 * Real.pi)) = -α ^ 2 * D₀ + R'₀ := by
  rw [constSymbol_def]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [mul_div_cancel₀ _ hpi]

/-- The unbounded constant-coefficient linearised operator `L = D₀ ∂_{xx} + R'₀` on `L²(ℝ; ℂ)`,
defined via Plancherel unitary conjugation of the real multiplication operator with symbol
`constSymbol D₀ R'₀`. -/
def constLinOp (D₀ R'₀ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (MeasureTheory.mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀))

theorem constLinOp_def (D₀ R'₀ : ℝ) :
    constLinOp D₀ R'₀ =
      LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (MeasureTheory.mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀)) := by
  rfl

private theorem continuous_constSymbol (D₀ R'₀ : ℝ) : Continuous (constSymbol D₀ R'₀) := by
  have h : constSymbol D₀ R'₀ = fun ξ ↦ -(2 * Real.pi * ξ) ^ 2 * D₀ + R'₀ := by
    ext ξ; exact constSymbol_def D₀ R'₀ ξ
  rw [h]; fun_prop

/-- The constant-coefficient linearised operator `constLinOp D₀ R'₀` is self-adjoint on
`L²(ℝ; ℂ)`. -/
theorem isSelfAdjoint_constLinOp (D₀ R'₀ : ℝ) : IsSelfAdjoint (constLinOp D₀ R'₀) := by
  rw [constLinOp_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀)
      (continuous_constSymbol D₀ R'₀).aemeasurable)

/-- For `D₀ > 0`, the spectrum of `constLinOp D₀ R'₀` on `L²(ℝ; ℂ)` equals the closed real
half-line `(-∞, R'₀]` embedded in `ℂ`. -/
theorem constLinOp_spectrum_eq_ofReal_Iic {D₀ : ℝ} (hD₀ : 0 < D₀) (R'₀ : ℝ) :
    (constLinOp D₀ R'₀).spectrum = Complex.ofReal '' Iic R'₀ := by
  rw [constLinOp_def, LinearPMap.spectrum_unitaryConj,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure ℝ)
      (constSymbol D₀ R'₀) (continuous_constSymbol D₀ R'₀).aemeasurable]
  congr 1
  have hrange : constSymbol D₀ R'₀ '' (univ : Set ℝ) = Iic R'₀ := by
    ext r
    simp only [mem_image, mem_univ, true_and, mem_Iic]
    constructor
    · rintro ⟨ξ, rfl⟩
      rw [constSymbol_def]
      nlinarith [sq_nonneg (2 * Real.pi * ξ)]
    · intro hr
      refine ⟨Real.sqrt ((R'₀ - r) / D₀) / (2 * Real.pi), ?_⟩
      rw [constSymbol_wavenumber, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hr) hD₀.le)]
      field_simp [hD₀.ne']
      ring
  calc MeasureTheory.essentialRange (volume : Measure ℝ) (constSymbol D₀ R'₀)
      = MeasureTheory.essentialRange ((volume : Measure ℝ).restrict univ) (constSymbol D₀ R'₀) := by
        rw [Measure.restrict_univ]
    _ = closure (constSymbol D₀ R'₀ '' univ) :=
        MeasureTheory.essentialRange_restrict_volume_eq_closure_image isOpen_univ
          (continuous_constSymbol D₀ R'₀).continuousOn
    _ = closure (Iic R'₀) := by rw [hrange]
    _ = Iic R'₀ := isClosed_Iic.closure_eq

/-- For `D₀ > 0`, the spectrum of `constLinOp D₀ R'₀` on `L²(ℝ; ℂ)` is given by the exact Fourier
dispersion relation `λ = -α² D₀ + R'₀` (`α ∈ ℝ`). -/
theorem constLinOp_spectrum_eq {D₀ : ℝ} (hD₀ : 0 < D₀) (R'₀ : ℝ) :
    (constLinOp D₀ R'₀).spectrum = {z : ℂ | ∃ α : ℝ, z = ((-α ^ 2 * D₀ + R'₀ : ℝ) : ℂ)} := by
  rw [constLinOp_spectrum_eq_ofReal_Iic hD₀ R'₀]
  ext z
  simp only [mem_image, mem_Iic, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Real.sqrt ((R'₀ - r) / D₀), ?_⟩
    congr 1
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hr) hD₀.le)]
    field_simp [hD₀.ne']
    ring
  · rintro ⟨α, rfl⟩
    exact ⟨-α ^ 2 * D₀ + R'₀, by nlinarith [sq_nonneg α], rfl⟩

/-! ### Compatibility with Classical Differentiation on Schwartz Space -/

private theorem hasTemperateGrowth_laplacianSymbol_real :
    (TauCeti.laplacianSymbol : ℝ → ℝ).HasTemperateGrowth := by
  have h : (TauCeti.laplacianSymbol : ℝ → ℝ) =
      fun ξ : ℝ ↦ (-(2 * Real.pi) ^ 2) * (‖ξ‖ ^ 2) := by
    ext ξ
    rw [TauCeti.laplacianSymbol_apply]
    ring
  rw [h]
  have hconst : (fun _ : ℝ ↦ (-(2 * Real.pi) ^ 2 : ℝ)).HasTemperateGrowth := by fun_prop
  exact hconst.mul (Function.hasTemperateGrowth_norm_sq ℝ)

private theorem fourier_constLin_schwartz_ae (D₀ R'₀ : ℝ) (p : 𝓢(ℝ, ℂ)) :
    (fun ξ : ℝ ↦ (constSymbol D₀ R'₀ ξ : ℂ) * ((𝓕 p).toLp 2 volume : ℝ → ℂ) ξ) =ᵐ[volume]
      ⇑(𝓕 ((D₀ : ℂ) • (Δ p) + (R'₀ : ℂ) • p) : 𝓢(ℝ, ℂ)) := by
  have hlap : (𝓕 (Δ p) : 𝓢(ℝ, ℂ)) =
      SchwartzMap.smulLeftCLM ℂ (TauCeti.laplacianSymbol : ℝ → ℝ) (𝓕 p) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol,
      SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq]
  have hlin : (𝓕 ((D₀ : ℂ) • (Δ p) + (R'₀ : ℂ) • p) : 𝓢(ℝ, ℂ)) =
      (D₀ : ℂ) • (𝓕 (Δ p) : 𝓢(ℝ, ℂ)) + (R'₀ : ℂ) • (𝓕 p : 𝓢(ℝ, ℂ)) := by
    rw [FourierAdd.fourier_add, FourierSMul.fourier_smul, FourierSMul.fourier_smul]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 p) 2 volume] with ξ hξ
  rw [hξ, hlin, hlap]
  simp only [add_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_laplacianSymbol_real,
    TauCeti.laplacianSymbol_apply, smul_eq_mul, Complex.real_smul, Real.norm_eq_abs, sq_abs]
  rw [constSymbol_def]
  push_cast
  ring

/-- Every Schwartz function `p : 𝓢(ℝ, ℂ)` belongs to the operator domain of `constLinOp D₀ R'₀`. -/
theorem schwartz_mem_constLinOp_domain (D₀ R'₀ : ℝ) (p : 𝓢(ℝ, ℂ)) :
    p.toLp 2 volume ∈ (constLinOp D₀ R'₀).domain := by
  rw [constLinOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    MeasureTheory.mem_mulRealLp_domain_iff]
  have hF : (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.symm (p.toLp 2 volume) =
      (𝓕 p).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq p
  rw [hF]
  exact ((𝓕 ((D₀ : ℂ) • (Δ p) + (R'₀ : ℂ) • p) : 𝓢(ℝ, ℂ)).memLp 2 volume).ae_eq
    (fourier_constLin_schwartz_ae D₀ R'₀ p).symm

/-- On Schwartz functions `p : 𝓢(ℝ, ℂ)`, `constLinOp D₀ R'₀` agrees with the classical differential
operator `D₀ Δ p + R'₀ p`. -/
theorem constLinOp_schwartz_apply (D₀ R'₀ : ℝ) (p : 𝓢(ℝ, ℂ)) :
    constLinOp D₀ R'₀ ⟨p.toLp 2 volume, schwartz_mem_constLinOp_domain D₀ R'₀ p⟩ =
      (D₀ : ℂ) • (Δ p).toLp 2 volume + (R'₀ : ℂ) • p.toLp 2 volume := by
  set q : 𝓢(ℝ, ℂ) := (D₀ : ℂ) • (Δ p) + (R'₀ : ℂ) • p
  have hmem_mul :
      (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.symm (p.toLp 2 volume) ∈
        (MeasureTheory.mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀)).domain :=
    (LinearPMap.mem_unitaryConj_domain_iff
      (U := (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm)
      (A := MeasureTheory.mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀))).mp
      (schwartz_mem_constLinOp_domain D₀ R'₀ p)
  have hmul_eq :
      MeasureTheory.mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀)
        ⟨(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.symm (p.toLp 2 volume), hmem_mul⟩ =
      (𝓕 q).toLp 2 volume := by
    apply MeasureTheory.Lp.ext
    have h1 := MeasureTheory.coeFn_mulRealLp_apply (volume : Measure ℝ) (constSymbol D₀ R'₀)
      ⟨(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.symm (p.toLp 2 volume), hmem_mul⟩
    have h2 : (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.symm (p.toLp 2 volume) =
        (𝓕 p).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq p
    have h1' :
        (fun x ↦ (constSymbol D₀ R'₀ x : ℂ) *
          (((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.symm (p.toLp 2 volume) :
            Lp ℂ 2 volume) : ℝ → ℂ) x) =ᵐ[volume]
        fun x ↦ (constSymbol D₀ R'₀ x : ℂ) * ((𝓕 p).toLp 2 volume : ℝ → ℂ) x := by
      rw [h2]
    exact ((h1.trans h1').trans (fourier_constLin_schwartz_ae D₀ R'₀ p)).trans
      (SchwartzMap.coeFn_toLp (𝓕 q) 2 volume).symm
  change LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (MeasureTheory.mulRealLp (volume : Measure ℝ) (constSymbol D₀ R'₀))
    ⟨p.toLp 2 volume, schwartz_mem_constLinOp_domain D₀ R'₀ p⟩ = _
  rw [LinearPMap.unitaryConj_apply, hmul_eq, ← SchwartzMap.toLp_fourier_eq q]
  change 𝓕⁻ (𝓕 (q.toLp 2 volume)) = _
  rw [FourierPair.fourierInv_fourier_eq]
  have h := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add ((D₀ : ℂ) • (Δ p)) ((R'₀ : ℂ) • p)
  simp only [SchwartzMap.toLpCLM_apply, map_smul] at h
  exact h

/-! ### Spectral Stability of the Constant Solutions `u = 0` and `u = 1` -/

/-- **Spectral stability of the constant solution `u = 0`**: for `0 < a < b`, `k ≠ 0`, and
`Φ(0) < 0`, the entire `L²(ℝ; ℂ)` spectrum of `constLinOp (D(0)) (R'(0))` lies strictly in the
open left half-plane `{λ : ℂ | λ.re < 0}`. -/
theorem constLinOp_zero_spectrally_stable {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : k ≠ 0)
    (hPhi0 : quadPhi a b 0 < 0) :
    ∀ lam ∈ (constLinOp (quadD a b 0) (quadReactionDeriv a b k 0)).spectrum, lam.re < 0 := by
  have hD0 : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  rw [constLinOp_spectrum_eq_ofReal_Iic hD0]
  rintro lam ⟨r, hr, rfl⟩
  rw [Complex.ofReal_re]
  exact hr.trans_lt (quadReactionDeriv_zero_neg ha hab hk hPhi0)

/-- **Spectral stability dichotomy for the constant solution `u = 1`**: for `a < b < 1` and `k ≠ 0`,
`u = 1` is spectrally stable in `L²(ℝ; ℂ)` if and only if `a + b < 1`. -/
theorem constLinOp_one_spectrally_stable_iff {a b k : ℝ} (hab : a < b) (hb : b < 1) (hk : k ≠ 0) :
    (∀ lam ∈ (constLinOp (quadD a b 1) (quadReactionDeriv a b k 1)).spectrum, lam.re < 0) ↔
      a + b < 1 := by
  have hD1 : 0 < quadD a b 1 := quadD_pos_of_gt hab hb
  rw [constLinOp_spectrum_eq_ofReal_Iic hD1, ← quadReactionDeriv_one_neg_iff hD1.ne' hk]
  constructor
  · intro h
    have hmem : (quadReactionDeriv a b k 1 : ℂ) ∈
        Complex.ofReal '' Iic (quadReactionDeriv a b k 1) :=
      ⟨quadReactionDeriv a b k 1, le_rfl, rfl⟩
    simpa [Complex.ofReal_re] using h _ hmem
  · rintro hneg lam ⟨r, hr, rfl⟩
    rw [Complex.ofReal_re]
    exact hr.trans_lt hneg

/-- At the critical parameter sum `a + b = 1` (with `a < b < 1`), `0` lies in the `L²(ℝ; ℂ)`
spectrum of the linearised operator around `u = 1`. -/
theorem constLinOp_one_zero_mem_spectrum {a b k : ℝ} (hab : a < b) (hb : b < 1)
    (hsum : a + b = 1) :
    (0 : ℂ) ∈ (constLinOp (quadD a b 1) (quadReactionDeriv a b k 1)).spectrum := by
  have hD1 : 0 < quadD a b 1 := quadD_pos_of_gt hab hb
  have hR'1 : quadReactionDeriv a b k 1 = 0 := by
    rw [(quadReactionDeriv_one hD1.ne').2, show 1 - a - b = 0 by linarith, mul_zero]
  rw [constLinOp_spectrum_eq_ofReal_Iic hD1, hR'1]
  exact ⟨0, le_rfl, Complex.ofReal_zero⟩

/-- **Long-wavelength instability of `u = 1` for `a + b > 1`**: the instability cutoff
`R'(1) / D(1)` is strictly positive, and every spatial wavenumber `α` with
`α² < R'(1) / D(1)` produces a strictly positive real spectral value
`λ = -α² D(1) + R'(1) > 0` in the `L²(ℝ; ℂ)` spectrum. -/
theorem constLinOp_one_unstable_long_wavelength {a b k : ℝ} (hab : a < b) (hb : b < 1)
    (hk : k ≠ 0) (hsum : 1 < a + b) :
    0 < quadReactionDeriv a b k 1 / quadD a b 1 ∧
    ∀ α : ℝ, α ^ 2 < quadReactionDeriv a b k 1 / quadD a b 1 →
      ((-α ^ 2 * quadD a b 1 + quadReactionDeriv a b k 1 : ℝ) : ℂ) ∈
          (constLinOp (quadD a b 1) (quadReactionDeriv a b k 1)).spectrum ∧
      0 < -α ^ 2 * quadD a b 1 + quadReactionDeriv a b k 1 := by
  have hD1 : 0 < quadD a b 1 := quadD_pos_of_gt hab hb
  have hR'1 : 0 < quadReactionDeriv a b k 1 :=
    (quadReactionDeriv_one_pos_iff hD1.ne' hk).mpr hsum
  refine ⟨div_pos hR'1 hD1, fun α hα ↦ ?_⟩
  have hpos : 0 < -α ^ 2 * quadD a b 1 + quadReactionDeriv a b k 1 := by
    have hmul := (lt_div_iff₀ hD1).mp hα
    linarith
  rw [constLinOp_spectrum_eq hD1]
  exact ⟨⟨α, rfl⟩, hpos⟩

end Papers.arxiv_2309_00204
