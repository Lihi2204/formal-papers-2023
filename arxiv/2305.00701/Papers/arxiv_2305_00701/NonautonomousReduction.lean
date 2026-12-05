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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_00701.NonlocalLagrangian

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous Jacobi Reduction and the Time-Independent Exponential Case

This module formalizes Section 3 (introductory reduction) and Subsection 3.1 (the `∂_t φ = 0`
case and Painlevé–Gambier IV / XX applications) of Mattia Scomparin's *"First integrals of
nonlinear differential equations from nonlocal constants"* (`arXiv:2305.00701v1`):

1. **Non-autonomous Gorni–Zampieri reduction**: evaluates the infinitesimal Lagrangian variation
   `perturbedVariation` of the Nucci–Tamizhmani Lagrangian along the exponential-shift family
   `expShiftFamily`, reduces `gorniZampieriNonlocalConst` to `nonautonomousFactor` up to an
   initial boundary constant, and derives the planar compatibility PDE system, the linear
   first-order PDE for `b`, the repaired explicit formula for `b`, and the nonlinear Riccati-type
   PDE for `Bbar`.
2. **The `∂_t φ = 0` case**: verifies the explicit square-root solution `ptZeroBbar`, establishes
   both sign-consistent forms of the nonlocal constant theorem (`nonautonomousPtZeroIntegral` and
   `nonautonomousPtZeroIntegralNeg`), proves the autonomous-reduction remark when `∂_t λ` depends
   only on `t`, and provides explicit counterexamples documenting the source discrepancies in
   intermediate
   formulas and the sign mismatch in Theorem 3.1.
3. **Non-autonomous Painlevé–Gambier IV and XX**: derives the conserved nonlocal constants for
   Painlevé–Gambier equations IV and XX directly from the `∂_t φ = 0` theorem, together with
   explicit derivative identities and non-vacuity checks.

## Main declarations

* `nonautonomousFactor`: factored non-autonomous Gorni–Zampieri expression
  `(x'(t) + σ Bbar(t, x(t))) a(t, x(t)) exp(φ(t, x(t))) exp(σ ∫_{t₀}^t b(τ, x(τ)) dτ)`.
* `perturbedVariation_nucciLagrangian_expShiftFamily`,
  `gorniZampieriNonlocalConst_nucciLagrangian_expShiftFamily`: exact evaluation of the perturbed
  variation and reduction of the nonlocal constant to `nonautonomousFactor` plus an initial term.
* `nonautonomousCompatibilitySystem`, `nonautonomous_b_pde_of_compatibility`,
  `nonautonomous_b_eq_of_compatibility`, `nonautonomous_Bbar_pde_of_compatibility`,
  `fgh_verbatim_counterexample`: planar compatibility system, linear PDE for `b`, repaired formula
  for `b` restoring the missing `a⁻¹`, nonlinear PDE for `Bbar`, and counterexample to the
  verbatim formula without `a⁻¹`.
* `ptZeroBbar`, `ptZeroBbar_pde_eq`, `ptZeroBbar_compatibility`,
  `ptZero_intermediate_errata_witness`, `ptZero_lol_verbatim_counterexample`: explicit solution of
  the `∂_t φ = 0` PDE, compatibility in the autonomous subcase, and counterexamples to the
  intermediate sign/factor slips.
* `nonautonomousPtZeroIntegral`, `nonautonomousPtZeroIntegralNeg`,
  `nonautonomousPtZeroIntegral_verbatim_counterexample`, `hasDerivAt_nonautonomousPtZeroIntegral`,
  `nonautonomousPtZeroIntegral_eq_const`, `hasDerivAt_nonautonomousPtZeroIntegralNeg`,
  `nonautonomousPtZeroIntegralNeg_eq_const`: both repaired sign conventions of the `∂_t φ = 0`
  conservation theorem and counterexample to the verbatim mixed-sign combination.
* `partialFst_B_eq_zero_of_partialFst_lam_eq`: autonomy criterion and local reduction when
  `∂_t λ = ψ'(t)`.
* `painleveIVResidual`, `IsPainleveIVSolOn`, `painleveIVNonlocalConst`,
  `hasDerivAt_painleveIVNonlocalConst`, `painleveIVNonlocalConst_eq_const`:
  Painlevé–Gambier IV ODE and conserved nonlocal constant.
* `painleveXXResidual`, `IsPainleveXXSolOn`, `painleveXXNonlocalConst`,
  `hasDerivAt_painleveXXNonlocalConst`, `painleveXXNonlocalConst_eq_const`:
  Painlevé–Gambier XX ODE and conserved nonlocal constant.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`, Section 3
  and Subsection 3.1):
  * `\eqref{eq:mkj}`–`\eqref{eq:ddd}` (lines 283–314): `nonautonomousFactor`,
    `perturbedVariation_nucciLagrangian_expShiftFamily`,
    `gorniZampieriNonlocalConst_nucciLagrangian_expShiftFamily`.
  * `\eqref{eq:klk}`–`\eqref{eq:kjl}` (lines 323–351): `nonautonomousCompatibilitySystem`,
    `nonautonomous_b_pde_of_compatibility`, `nonautonomous_b_eq_of_compatibility`,
    `nonautonomous_Bbar_pde_of_compatibility`, `fgh_verbatim_counterexample`.
  * `\eqref{eq:ghj}`–`\eqref{eq:ddddsd}` (lines 363–390): `ptZeroBbar`, `ptZeroBbar_pde_eq`,
    `ptZeroBbar_compatibility`, `ptZero_intermediate_errata_witness`.
  * Theorem `\ref{teo:xxffx}`, `\eqref{eq:Il}`, `\eqref{eq:lol}` (lines 393–410):
    `nonautonomousPtZeroIntegral`, `nonautonomousPtZeroIntegralNeg`,
    `nonautonomousPtZeroIntegral_verbatim_counterexample`,
    `ptZero_lol_verbatim_counterexample`, `hasDerivAt_nonautonomousPtZeroIntegral`,
    `nonautonomousPtZeroIntegral_eq_const`, `nonautonomousPtZeroIntegralNeg_eq_const`.
  * Remark `\ref{rem:1}` (lines 414–417): `partialFst_B_eq_zero_of_partialFst_lam_eq`.
  * Subsection `\ref{sec:lkjhg}`, `\eqref{eq:Painlevesd}`, `\eqref{eq:Painlevesgfgfd}`
    (lines 426–452): `painleveIVResidual`, `painleveIVNonlocalConst`,
    `painleveIVNonlocalConst_eq_const`, `painleveXXResidual`, `painleveXXNonlocalConst`,
    `painleveXXNonlocalConst_eq_const`.

## Formalization notes

* `\eqref{eq:fgh}` (line 345) omits the factor `a⁻¹` on the first term `∓ ∂_t a`; the repaired
  identity `nonautonomous_b_eq_of_compatibility` restores `a⁻¹` (matching `\eqref{eq:kjl}`), and
  `fgh_verbatim_counterexample` refutes the verbatim expression.
* `\eqref{eq:lkiqw}` (line 379) drops the minus sign, `\eqref{eq:lkop}` (line 383) and
  `\eqref{eq:ddddsd}` (line 389) omit the factor `Bbar` multiplying `-(1/2) ∂_x φ`, and
  `\eqref{eq:lol}` (line 406) equates a spatial integral with a time-corrected boundary formula;
  these are refuted by `ptZero_intermediate_errata_witness` and
  `ptZero_lol_verbatim_counterexample`.
* Theorem `\ref{teo:xxffx}` (`\eqref{eq:Il}`, lines 393–398) pairs `∂_x λ = -e^φ B` with
  `+ λ - ∫ ∂_t λ dt`, which is refuted by `nonautonomousPtZeroIntegral_verbatim_counterexample`.
  Both sign-consistent repairs are proved in `nonautonomousPtZeroIntegral_eq_const`
  (`∂_x λ = +e^φ B`, matching the Painlevé–Gambier examples) and
  `nonautonomousPtZeroIntegralNeg_eq_const` (`∂_x λ = -e^φ B`, matching Remark `\ref{rem:1}`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Non-Autonomous Gorni–Zampieri Reduction -/

section NonautonomousReduction

/-- Factored non-autonomous Gorni–Zampieri expression
`(x'(t) + σ Bbar(t, x(t))) * a(t, x(t)) * exp(φ(t, x(t))) * exp(σ ∫_{t₀}^t b(τ, x(τ)) dτ)`. -/
noncomputable def nonautonomousFactor (Bbar a φ b : ℝ × ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ σ t : ℝ) : ℝ :=
  (deriv x t + σ * Bbar (t, x t)) * a (t, x t) * Real.exp (φ (t, x t)) *
    Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ))

/-- Definitional unfolding of `nonautonomousFactor`. -/
theorem nonautonomousFactor_def (Bbar a φ b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    nonautonomousFactor Bbar a φ b x t₀ σ t =
      (deriv x t + σ * Bbar (t, x t)) * a (t, x t) * Real.exp (φ (t, x t)) *
        Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ)) := rfl

private lemma hasDerivAt_exp_int {Ω : Set (ℝ × ℝ)} {b : ℝ × ℝ → ℝ} (hb : ContinuousOn b Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContinuousOn x J)
    (hmap : ∀ τ ∈ J, (τ, x τ) ∈ Ω) {t₀ s : ℝ} (ht₀ : t₀ ∈ J) (hs : s ∈ J) (σ : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (σ * ∫ u in t₀..τ, b (u, x u)))
      (σ * b (s, x s) * Real.exp (σ * ∫ u in t₀..s, b (u, x u))) s := by
  have hbcomp : ContinuousOn (fun τ ↦ b (τ, x τ)) J :=
    hb.comp (continuous_id.continuousOn.prodMk hx) hmap
  have hint : HasDerivAt (fun τ ↦ ∫ u in t₀..τ, b (u, x u)) (b (s, x s)) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hbcomp.mono (hJc.ordConnected.uIcc_subset ht₀ hs)).intervalIntegrable)
      (hbcomp.stronglyMeasurableAtFilter hJ s hs)
      (hbcomp.continuousAt (hJ.mem_nhds hs))
  convert (hint.const_mul σ).exp using 1
  ring

private lemma hasDerivAt_expShift_coeff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a Ω) (hb : ContinuousOn b Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 1 x J)
    (hmap : ∀ τ ∈ J, (τ, x τ) ∈ Ω) {t₀ s : ℝ} (ht₀ : t₀ ∈ J) (hs : s ∈ J) (σ : ℝ) :
    HasDerivAt (fun τ ↦ a (τ, x τ) * Real.exp (σ * ∫ u in t₀..τ, b (u, x u)))
      ((partialFst a (s, x s) + partialSnd a (s, x s) * deriv x s +
          σ * a (s, x s) * b (s, x s)) *
        Real.exp (σ * ∫ u in t₀..s, b (u, x u))) s := by
  have hxs : HasDerivAt x (deriv x s) s :=
    ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have hda : HasDerivAt (fun τ ↦ a (τ, x τ))
      (partialFst a (s, x s) + partialSnd a (s, x s) * deriv x s) s :=
    hasDerivAt_comp_graph_real hΩ ha (hmap s hs) hxs
  have hdE := hasDerivAt_exp_int hb hJ hJc hx.continuousOn hmap ht₀ hs σ
  convert hda.fun_mul hdE using 1
  ring

/-- **Infinitesimal variation of the Nucci–Tamizhmani Lagrangian along the exponential-shift
family**: under `∂_t δ₁ - ∂_x δ₂ = exp(φ) B`, the variation `perturbedVariation` splits into a
total derivative `(a δ₁ E)'`, a quadratic-velocity term proportional to `(1/2) a ∂_x φ + ∂_x a`,
and linear/zeroth-order terms. -/
theorem perturbedVariation_nucciLagrangian_expShiftFamily {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ δ₁ δ₂ B a b : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hδ₁ : ContDiffOn ℝ 1 δ₁ Ω) (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hb : ContinuousOn b Ω)
    (hcompat : ∀ p ∈ Ω, partialFst δ₁ p - partialSnd δ₂ p = Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 1 x J)
    (hmap : ∀ τ ∈ J, (τ, x τ) ∈ Ω) {t₀ s : ℝ} (ht₀ : t₀ ∈ J) (hs : s ∈ J) (σ : ℝ) :
    perturbedVariation (nucciLagrangian φ δ₁ δ₂) (expShiftFamily a b x t₀ σ) s =
      deriv (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) *
          Real.exp (σ * ∫ u in t₀..τ, b (u, x u))) s +
        ((1 / 2) * a (s, x s) * partialSnd φ (s, x s) + partialSnd a (s, x s)) *
          Real.exp (φ (s, x s)) * deriv x s ^ 2 *
          Real.exp (σ * ∫ u in t₀..s, b (u, x u)) +
        ((partialFst a (s, x s) + σ * a (s, x s) * b (s, x s)) *
            Real.exp (φ (s, x s)) * deriv x s -
          a (s, x s) * Real.exp (φ (s, x s)) * B (s, x s)) *
          Real.exp (σ * ∫ u in t₀..s, b (u, x u)) := by
  let E : ℝ → ℝ := fun τ ↦ Real.exp (σ * ∫ u in t₀..τ, b (u, x u))
  let ξ : ℝ → ℝ := fun τ ↦ a (τ, x τ) * E τ
  let ξ' : ℝ := (partialFst a (s, x s) + partialSnd a (s, x s) * deriv x s +
    σ * a (s, x s) * b (s, x s)) * E s
  have hxs : HasDerivAt x (deriv x s) s :=
    ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have hdξ : HasDerivAt ξ ξ' s :=
    hasDerivAt_expShift_coeff hΩ ha hb hJ hJc hx hmap ht₀ hs σ
  have hderiv_fam : ∀ ε : ℝ,
      deriv (expShiftFamily a b x t₀ σ ε) s = deriv x s + ε * ξ' := fun ε ↦ by
    have hfun : expShiftFamily a b x t₀ σ ε = fun τ ↦ x τ + ε * ξ τ := by
      ext τ; rw [expShiftFamily_apply]; ring
    rw [hfun]; exact (hxs.fun_add (hdξ.const_mul ε)).deriv
  have hq : HasDerivAt (fun ε ↦ expShiftFamily a b x t₀ σ ε s) (ξ s) 0 :=
    hasDerivAt_expShiftFamily_param a b x t₀ σ s
  have hv : HasDerivAt (fun ε ↦ deriv (expShiftFamily a b x t₀ σ ε) s) ξ' 0 := by
    rw [show (fun ε ↦ deriv (expShiftFamily a b x t₀ σ ε) s) = fun ε ↦ deriv x s + ε * ξ' from
      funext hderiv_fam]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ξ').const_add (deriv x s)
  have hq0 : expShiftFamily a b x t₀ σ 0 s = x s := by rw [expShiftFamily_apply]; ring
  have hv0 : deriv (expShiftFamily a b x t₀ σ 0) s = deriv x s := by rw [expShiftFamily_zero]
  have hφ_comp : HasDerivAt (fun ε ↦ φ (s, expShiftFamily a b x t₀ σ ε s))
      (partialSnd φ (s, x s) * ξ s) 0 := by
    have hy : HasDerivAt (fun q ↦ φ (s, q)) (partialSnd φ (s, x s))
        (expShiftFamily a b x t₀ σ 0 s) := by
      rw [hq0]; exact (hφ.differentiableAt_snd hΩ le_rfl (hmap s hs)).hasDerivAt
    exact hy.comp (0 : ℝ) hq
  have hδ₁_comp : HasDerivAt (fun ε ↦ δ₁ (s, expShiftFamily a b x t₀ σ ε s))
      (partialSnd δ₁ (s, x s) * ξ s) 0 := by
    have hy : HasDerivAt (fun q ↦ δ₁ (s, q)) (partialSnd δ₁ (s, x s))
        (expShiftFamily a b x t₀ σ 0 s) := by
      rw [hq0]; exact (hδ₁.differentiableAt_snd hΩ le_rfl (hmap s hs)).hasDerivAt
    exact hy.comp (0 : ℝ) hq
  have hδ₂_comp : HasDerivAt (fun ε ↦ δ₂ (s, expShiftFamily a b x t₀ σ ε s))
      (partialSnd δ₂ (s, x s) * ξ s) 0 := by
    have hy : HasDerivAt (fun q ↦ δ₂ (s, q)) (partialSnd δ₂ (s, x s))
        (expShiftFamily a b x t₀ σ 0 s) := by
      rw [hq0]; exact (hδ₂.differentiableAt_snd hΩ le_rfl (hmap s hs)).hasDerivAt
    exact hy.comp (0 : ℝ) hq
  have hv2 : HasDerivAt (fun ε ↦ deriv (expShiftFamily a b x t₀ σ ε) s ^ 2)
      (2 * deriv x s * ξ') 0 := by simpa [hv0, mul_assoc] using hv.fun_pow 2
  have hterm1 : HasDerivAt
      (fun ε ↦ (1 / 2) * Real.exp (φ (s, expShiftFamily a b x t₀ σ ε s)) *
        deriv (expShiftFamily a b x t₀ σ ε) s ^ 2)
      (((1 / 2) * (Real.exp (φ (s, x s)) * (partialSnd φ (s, x s) * ξ s))) * deriv x s ^ 2 +
        ((1 / 2) * Real.exp (φ (s, x s))) * (2 * deriv x s * ξ')) 0 := by
    simpa only [hq0, hv0] using (hφ_comp.exp.const_mul (1 / 2)).fun_mul hv2
  have hterm2 : HasDerivAt
      (fun ε ↦ δ₁ (s, expShiftFamily a b x t₀ σ ε s) * deriv (expShiftFamily a b x t₀ σ ε) s)
      ((partialSnd δ₁ (s, x s) * ξ s) * deriv x s + δ₁ (s, x s) * ξ') 0 := by
    simpa only [hq0, hv0] using hδ₁_comp.fun_mul hv
  have hL : HasDerivAt
      (fun ε ↦ nucciLagrangian φ δ₁ δ₂ s
        (expShiftFamily a b x t₀ σ ε s, deriv (expShiftFamily a b x t₀ σ ε) s))
      ((((1 / 2) * (Real.exp (φ (s, x s)) * (partialSnd φ (s, x s) * ξ s))) * deriv x s ^ 2 +
          ((1 / 2) * Real.exp (φ (s, x s))) * (2 * deriv x s * ξ')) +
        ((partialSnd δ₁ (s, x s) * ξ s) * deriv x s + δ₁ (s, x s) * ξ') +
        partialSnd δ₂ (s, x s) * ξ s) 0 := by
    rw [show (fun ε ↦ nucciLagrangian φ δ₁ δ₂ s
          (expShiftFamily a b x t₀ σ ε s, deriv (expShiftFamily a b x t₀ σ ε) s)) =
        fun ε ↦ (1 / 2) * Real.exp (φ (s, expShiftFamily a b x t₀ σ ε s)) *
            deriv (expShiftFamily a b x t₀ σ ε) s ^ 2 +
          δ₁ (s, expShiftFamily a b x t₀ σ ε s) * deriv (expShiftFamily a b x t₀ σ ε) s +
          δ₂ (s, expShiftFamily a b x t₀ σ ε s) from
      funext fun ε ↦ nucciLagrangian_apply φ δ₁ δ₂ s _ _]
    exact (hterm1.fun_add hterm2).fun_add hδ₂_comp
  have hδ₁t := hasDerivAt_comp_graph_real hΩ hδ₁ (hmap s hs) hxs
  have hd_tot : HasDerivAt (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) * E τ)
      ((partialFst δ₁ (s, x s) + partialSnd δ₁ (s, x s) * deriv x s) * ξ s +
        δ₁ (s, x s) * ξ') s := by
    rw [show (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) * E τ) = fun τ ↦ δ₁ (τ, x τ) * ξ τ by
      ext τ; dsimp only [ξ]; ring]
    exact hδ₁t.fun_mul hdξ
  have hc := hcompat (s, x s) (hmap s hs)
  rw [perturbedVariation_def, hL.deriv, hd_tot.deriv]
  dsimp only [ξ, ξ', E]
  linear_combination -(a (s, x s) * Real.exp (σ * ∫ u in t₀..s, b (u, x u))) * hc

/-- **Reduction of the Gorni–Zampieri nonlocal constant for the non-autonomous Jacobi equation**:
when `a = exp(-φ / 2)`, `B = b * Bbar`, `σ² = 1`, and
`d/ds [a e^φ Bbar] = -σ (∂_t a + σ a b) e^φ x'` along `x`, the Gorni–Zampieri nonlocal constant
equals `nonautonomousFactor Bbar a φ b x t₀ σ t` plus the initial boundary term
`a(t₀, x(t₀)) * (δ₁(t₀, x(t₀)) - σ exp(φ(t₀, x(t₀))) Bbar(t₀, x(t₀)))`. -/
theorem gorniZampieriNonlocalConst_nucciLagrangian_expShiftFamily {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {φ δ₁ δ₂ B a b Bbar : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hδ₁ : ContDiffOn ℝ 1 δ₁ Ω) (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω)
    (hb : ContinuousOn b Ω) (hBbar : ContDiffOn ℝ 1 Bbar Ω)
    (ha_eq : ∀ p ∈ Ω, a p = Real.exp (-φ p / 2))
    (hcompat : ∀ p ∈ Ω, partialFst δ₁ p - partialSnd δ₂ p = Real.exp (φ p) * B p)
    (hB_eq : ∀ p ∈ Ω, B p = b p * Bbar p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 1 x J)
    (hmap : ∀ τ ∈ J, (τ, x τ) ∈ Ω) {t₀ t σ : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J)
    (hσ : σ ^ 2 = 1)
    (hdd : ∀ s ∈ J,
      deriv (fun τ ↦ a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) s =
        -σ * (partialFst a (s, x s) + σ * a (s, x s) * b (s, x s)) *
          Real.exp (φ (s, x s)) * deriv x s) :
    gorniZampieriNonlocalConst (nucciLagrangian φ δ₁ δ₂) (expShiftFamily a b x t₀ σ) t₀ t =
      nonautonomousFactor Bbar a φ b x t₀ σ t +
        a (t₀, x t₀) * (δ₁ (t₀, x t₀) - σ * Real.exp (φ (t₀, x t₀)) * Bbar (t₀, x t₀)) := by
  have ha : ContDiffOn ℝ 1 a Ω := ((hφ.neg.div_const 2).exp).congr fun p hp ↦ ha_eq p hp
  have ha_snd : ∀ p ∈ Ω, (1 / 2) * a p * partialSnd φ p + partialSnd a p = 0 := by
    intro p hp
    rw [partialSnd_congrOn hΩ hp ha_eq, partialSnd_def (fun q ↦ Real.exp (-φ q / 2)),
      ((((hφ.differentiableAt_snd hΩ le_rfl hp).hasDerivAt).fun_neg.div_const 2).exp).deriv,
      ← partialSnd_def, ha_eq p hp]
    ring
  let E : ℝ → ℝ := fun τ ↦ Real.exp (σ * ∫ u in t₀..τ, b (u, x u))
  let F : ℝ → ℝ := fun τ ↦
    a (τ, x τ) * (δ₁ (τ, x τ) - σ * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) * E τ
  have hF_deriv : ∀ s ∈ J,
      HasDerivAt F (perturbedVariation (nucciLagrangian φ δ₁ δ₂)
        (expShiftFamily a b x t₀ σ) s) s := by
    intro s hs
    have hxs : HasDerivAt x (deriv x s) s :=
      ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    have hdE := hasDerivAt_exp_int hb hJ hJc hx.continuousOn hmap ht₀ hs σ
    have hd_aδ : HasDerivAt (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) * E τ)
        (deriv (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) * E τ) s) s :=
      (((hasDerivAt_comp_graph_real hΩ ha (hmap s hs) hxs).fun_mul
        (hasDerivAt_comp_graph_real hΩ hδ₁ (hmap s hs) hxs)).fun_mul
        hdE).differentiableAt.hasDerivAt
    have hdk : HasDerivAt (fun τ ↦ a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ))
        (deriv (fun τ ↦ a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) s) s :=
      (hasDerivAt_comp_graph_real hΩ ((ha.mul hφ.exp).mul hBbar) (hmap s hs)
        hxs).differentiableAt.hasDerivAt
    have hFeq : F = fun τ ↦
        a (τ, x τ) * δ₁ (τ, x τ) * E τ -
          σ * ((a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) * E τ) := by
      ext τ; dsimp only [F]; ring
    have hsub := hFeq ▸ hd_aδ.fun_sub ((hdk.fun_mul hdE).const_mul σ)
    refine hsub.congr_deriv ?_
    rw [perturbedVariation_nucciLagrangian_expShiftFamily hΩ hφ hδ₁ hδ₂ ha hb hcompat
      hJ hJc hx hmap ht₀ hs σ, ha_snd (s, x s) (hmap s hs), hdd s hs, hB_eq (s, x s) (hmap s hs)]
    dsimp only [E]
    linear_combination
      ((partialFst a (s, x s) + σ * a (s, x s) * b (s, x s)) * Real.exp (φ (s, x s)) *
        deriv x s * Real.exp (σ * ∫ u in t₀..s, b (u, x u)) -
        a (s, x s) * Real.exp (φ (s, x s)) * Bbar (s, x s) * b (s, x s) *
          Real.exp (σ * ∫ u in t₀..s, b (u, x u))) * hσ
  have hE_cont : ContinuousOn E J := by
    have hbcomp : ContinuousOn (fun τ ↦ b (τ, x τ)) J :=
      hb.comp (continuous_id.continuousOn.prodMk hx.continuousOn) hmap
    have hint_cont : ContinuousOn (fun τ ↦ ∫ u in t₀..τ, b (u, x u)) J := fun s hs ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((hbcomp.mono (hJc.ordConnected.uIcc_subset ht₀ hs)).intervalIntegrable)
        (hbcomp.stronglyMeasurableAtFilter hJ s hs)
        (hbcomp.continuousAt (hJ.mem_nhds hs))).continuousAt.continuousWithinAt
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hint_cont)
  have hF_deriv_cont : ContinuousOn
      (perturbedVariation (nucciLagrangian φ δ₁ δ₂) (expShiftFamily a b x t₀ σ)) J := by
    have hx_deriv_cont : ContinuousOn (deriv x) J := by
      refine ((hx.continuousOn_fderiv_of_isOpen hJ le_rfl).clm_apply
        (continuousOn_const (c := (1 : ℝ)))).congr fun s hs ↦ ?_
      have hfd := ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hfd.comp_hasDerivAt s (hasDerivAt_id s)).deriv.symm
    have hgraph : ContinuousOn (fun s ↦ (s, x s)) J :=
      continuous_id.continuousOn.prodMk hx.continuousOn
    have ha_cont := ha.continuousOn.comp hgraph hmap
    have heφ_cont : ContinuousOn (fun s ↦ Real.exp (φ (s, x s))) J :=
      Real.continuous_exp.comp_continuousOn (hφ.continuousOn.comp hgraph hmap)
    have hδ₁_cont := hδ₁.continuousOn.comp hgraph hmap
    have hBbar_cont := hBbar.continuousOn.comp hgraph hmap
    have hb_cont := hb.comp hgraph hmap
    have hpa_fst := (ha.partialFst (n := 0) hΩ).continuousOn.comp hgraph hmap
    have hpa_snd := (ha.partialSnd (n := 0) hΩ).continuousOn.comp hgraph hmap
    have hpδ₁_fst := (hδ₁.partialFst (n := 0) hΩ).continuousOn.comp hgraph hmap
    have hpδ₁_snd := (hδ₁.partialSnd (n := 0) hΩ).continuousOn.comp hgraph hmap
    have hexpr_cont : ContinuousOn
        (fun s ↦
          ((partialFst δ₁ (s, x s) + partialSnd δ₁ (s, x s) * deriv x s) *
              (a (s, x s) * E s) +
            δ₁ (s, x s) *
              ((partialFst a (s, x s) + partialSnd a (s, x s) * deriv x s +
                  σ * a (s, x s) * b (s, x s)) * E s)) +
            ((partialFst a (s, x s) + σ * a (s, x s) * b (s, x s)) *
                Real.exp (φ (s, x s)) * deriv x s -
              a (s, x s) * Real.exp (φ (s, x s)) * (b (s, x s) * Bbar (s, x s))) * E s) J :=
      (((hpδ₁_fst.add (hpδ₁_snd.mul hx_deriv_cont)).mul (ha_cont.mul hE_cont)).add
        (hδ₁_cont.mul (((hpa_fst.add (hpa_snd.mul hx_deriv_cont)).add
          ((continuousOn_const.mul ha_cont).mul hb_cont)).mul hE_cont))).add
        (((((hpa_fst.add ((continuousOn_const.mul ha_cont).mul hb_cont)).mul
            heφ_cont).mul hx_deriv_cont).sub
          ((ha_cont.mul heφ_cont).mul (hb_cont.mul hBbar_cont))).mul hE_cont)
    refine hexpr_cont.congr fun s hs ↦ ?_
    have hxs : HasDerivAt x (deriv x s) s :=
      ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    have hdξ := hasDerivAt_expShift_coeff hΩ ha hb hJ hJc hx hmap ht₀ hs σ
    have hδ₁t := hasDerivAt_comp_graph_real hΩ hδ₁ (hmap s hs) hxs
    have hdtot : HasDerivAt (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) * E τ)
        ((partialFst δ₁ (s, x s) + partialSnd δ₁ (s, x s) * deriv x s) * (a (s, x s) * E s) +
          δ₁ (s, x s) * ((partialFst a (s, x s) + partialSnd a (s, x s) * deriv x s +
            σ * a (s, x s) * b (s, x s)) * E s)) s := by
      have hfun : (fun τ ↦ a (τ, x τ) * δ₁ (τ, x τ) * E τ) =
          fun τ ↦ δ₁ (τ, x τ) * (a (τ, x τ) * E τ) := by
        ext τ
        ring
      rw [hfun]
      exact hδ₁t.fun_mul hdξ
    rw [perturbedVariation_nucciLagrangian_expShiftFamily hΩ hφ hδ₁ hδ₂ ha hb hcompat
      hJ hJc hx hmap ht₀ hs σ, ha_snd (s, x s) (hmap s hs), hB_eq (s, x s) (hmap s hs),
      hdtot.deriv]
    ring
  have hsub : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
  have hint_eq : (∫ s in t₀..t, perturbedVariation (nucciLagrangian φ δ₁ δ₂)
      (expShiftFamily a b x t₀ σ) s) = F t - F t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hF_deriv s (hsub hs)) (hF_deriv_cont.mono hsub).intervalIntegrable
  have hEt₀ : E t₀ = 1 := by
    simp [E]
  rw [gorniZampieriNonlocalConst_def, expShiftFamily_zero,
    lagrangianVelPart_nucciLagrangian, deriv_expShiftFamily_param, hint_eq, nonautonomousFactor_def]
  dsimp only [F]
  rw [hEt₀]
  dsimp only [E]
  ring

/-- Planar compatibility PDE system for the non-autonomous Jacobi reduction:
`∂_t (a e^φ Bbar) = 0` and `∂_x (a e^φ Bbar) = -σ (∂_t a + σ a b) e^φ` on `Ω`. -/
def nonautonomousCompatibilitySystem (a φ b Bbar : ℝ × ℝ → ℝ) (σ : ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    partialFst (fun q ↦ a q * Real.exp (φ q) * Bbar q) p = 0 ∧
      partialSnd (fun q ↦ a q * Real.exp (φ q) * Bbar q) p =
        -σ * (partialFst a p + σ * a p * b p) * Real.exp (φ p)

/-- Characterizes `nonautonomousCompatibilitySystem` pointwise on `Ω`. -/
@[simp, grind =]
theorem nonautonomousCompatibilitySystem_iff (a φ b Bbar : ℝ × ℝ → ℝ) (σ : ℝ)
    (Ω : Set (ℝ × ℝ)) :
    nonautonomousCompatibilitySystem a φ b Bbar σ Ω ↔
      ∀ p ∈ Ω,
        partialFst (fun q ↦ a q * Real.exp (φ q) * Bbar q) p = 0 ∧
          partialSnd (fun q ↦ a q * Real.exp (φ q) * Bbar q) p =
            -σ * (partialFst a p + σ * a p * b p) * Real.exp (φ p) :=
  Iff.rfl

/-- The planar compatibility system implies the curvewise differential relation along every `C¹`
curve mapping into `Ω`. -/
theorem deriv_prod_eq_of_nonautonomousCompatibilitySystem {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b Bbar : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hBbar : ContDiffOn ℝ 1 Bbar Ω) {σ : ℝ}
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hx : ContDiffOn ℝ 1 x J)
    (hmap : ∀ τ ∈ J, (τ, x τ) ∈ Ω) {s : ℝ} (hs : s ∈ J) :
    deriv (fun τ ↦ a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) s =
      -σ * (partialFst a (s, x s) + σ * a (s, x s) * b (s, x s)) *
        Real.exp (φ (s, x s)) * deriv x s := by
  have hk_cd : ContDiffOn ℝ 1 (fun q ↦ a q * Real.exp (φ q) * Bbar q) Ω :=
    (ha.mul hφ.exp).mul hBbar
  have hxs : HasDerivAt x (deriv x s) s :=
    ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have hd := hasDerivAt_comp_graph_real hΩ hk_cd (hmap s hs) hxs
  rcases hsys (s, x s) (hmap s hs) with ⟨h1, h2⟩
  rw [hd.deriv, h1, h2, zero_add]

/-- **Linear first-order PDE for `b` from compatibility**: when `a, φ, Bbar` are `C²` and `b` is
`C¹` on open `Ω` with `σ² = 1` and `nonautonomousCompatibilitySystem a φ b Bbar σ Ω`, mixed
partial symmetry `∂_t ∂_x k = ∂_x ∂_t k` implies
`a ∂_t b + (∂_t φ · a + ∂_t a) b + σ (∂_t φ · ∂_t a + ∂_t ∂_t a) = 0`. -/
theorem nonautonomous_b_pde_of_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b Bbar : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 2 a Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hb : ContDiffOn ℝ 1 b Ω) (hBbar : ContDiffOn ℝ 2 Bbar Ω)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    a p * partialFst b p + (partialFst φ p * a p + partialFst a p) * b p +
      σ * (partialFst φ p * partialFst a p + partialFst (partialFst a) p) = 0 := by
  let k : ℝ × ℝ → ℝ := fun q ↦ a q * Real.exp (φ q) * Bbar q
  have hk : ContDiffOn ℝ 2 k Ω := (ha.mul hφ.exp).mul hBbar
  have hschwarz : partialFst (partialSnd k) p = partialSnd (partialFst k) p :=
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hk hp
  have hzero : partialSnd (partialFst k) p = 0 := by
    rw [partialSnd_congrOn hΩ hp (fun q hq ↦ (hsys q hq).1), partialSnd_const]
  have hrhs_eq : EqOn (partialSnd k)
      (fun q ↦ -σ * (partialFst a q + σ * a q * b q) * Real.exp (φ q)) Ω :=
    fun q hq ↦ (hsys q hq).2
  have hderiv0 :
      partialFst (fun q ↦ -σ * (partialFst a q + σ * a q * b q) * Real.exp (φ q)) p = 0 := by
    rw [← partialFst_congrOn hΩ hp hrhs_eq, hschwarz, hzero]
  have ha1 : ContDiffOn ℝ 1 a Ω := ha.of_le one_le_two
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le one_le_two
  have hpa : ContDiffOn ℝ 1 (partialFst a) Ω := ha.partialFst hΩ
  have hda : DifferentiableAt ℝ (fun t ↦ a (t, p.2)) p.1 := ha1.differentiableAt_fst hΩ le_rfl hp
  have hdpa : DifferentiableAt ℝ (fun t ↦ partialFst a (t, p.2)) p.1 :=
    hpa.differentiableAt_fst hΩ le_rfl hp
  have hdb : DifferentiableAt ℝ (fun t ↦ b (t, p.2)) p.1 := hb.differentiableAt_fst hΩ le_rfl hp
  have hdφ : DifferentiableAt ℝ (fun t ↦ φ (t, p.2)) p.1 := hφ1.differentiableAt_fst hΩ le_rfl hp
  have hdeφ : DifferentiableAt ℝ (fun t ↦ Real.exp (φ (t, p.2))) p.1 := hdφ.exp
  have hbrack_diff : DifferentiableAt ℝ
      (fun t ↦ -σ * (partialFst a (t, p.2) + σ * a (t, p.2) * b (t, p.2))) p.1 :=
    (hdpa.add ((hda.const_mul σ).mul hdb)).const_mul (-σ)
  have hbrack_pf :
      partialFst (fun q ↦ -σ * (partialFst a q + σ * a q * b q)) p =
        -σ * (partialFst (partialFst a) p + σ * (partialFst a p * b p + a p * partialFst b p)) := by
    have h1 : HasDerivAt (fun t ↦ partialFst a (t, p.2)) (partialFst (partialFst a) p) p.1 :=
      hdpa.hasDerivAt
    have h2 : HasDerivAt (fun t ↦ a (t, p.2)) (partialFst a p) p.1 := hda.hasDerivAt
    have h3 : HasDerivAt (fun t ↦ b (t, p.2)) (partialFst b p) p.1 := hdb.hasDerivAt
    have h := (h1.fun_add ((h2.const_mul σ).fun_mul h3)).const_mul (-σ)
    rw [partialFst_def, h.deriv]
    ring
  have heφ_pf : partialFst (fun q ↦ Real.exp (φ q)) p = Real.exp (φ p) * partialFst φ p := by
    rw [partialFst_def]
    exact hdφ.hasDerivAt.exp.deriv
  rw [partialFst_mul hbrack_diff hdeφ, hbrack_pf, heφ_pf] at hderiv0
  have hprod :
      (-σ * Real.exp (φ p)) *
        (σ * (a p * partialFst b p + (partialFst φ p * a p + partialFst a p) * b p +
          σ * (partialFst φ p * partialFst a p + partialFst (partialFst a) p))) = 0 := by
    linear_combination hderiv0 -
      σ * Real.exp (φ p) * (partialFst φ p * partialFst a p + partialFst (partialFst a) p) * hσ
  have hσ_ne : σ ≠ 0 := by
    intro h0
    rw [h0] at hσ
    norm_num at hσ
  have hfac : -σ * Real.exp (φ p) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hσ_ne) (Real.exp_ne_zero _)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hfac)).resolve_left hσ_ne

/-- **Repaired explicit formula for `b` from compatibility**: from the second equation of
`nonautonomousCompatibilitySystem` with `σ² = 1` and `a p ≠ 0`,
`b p = -σ (a p)⁻¹ ∂_t a(p) - exp(-φ(p)) (a p)⁻¹ ∂_x (a e^φ Bbar)(p)`, restoring the missing
factor `(a p)⁻¹` on the first term. -/
theorem nonautonomous_b_eq_of_compatibility {Ω : Set (ℝ × ℝ)}
    {a φ b Bbar : ℝ × ℝ → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (ha0 : a p ≠ 0) :
    b p = -σ * (a p)⁻¹ * partialFst a p -
      Real.exp (-φ p) * (a p)⁻¹ * partialSnd (fun q ↦ a q * Real.exp (φ q) * Bbar q) p := by
  have hexp : Real.exp (-φ p) * Real.exp (φ p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have ha_inv : (a p)⁻¹ * a p = 1 := inv_mul_cancel₀ ha0
  rw [(hsys p hp).2]
  have hre : Real.exp (-φ p) * (a p)⁻¹ *
      (-σ * (partialFst a p + σ * a p * b p) * Real.exp (φ p)) =
      (Real.exp (-φ p) * Real.exp (φ p)) *
        ((a p)⁻¹ * (-σ * (partialFst a p + σ * a p * b p))) := by ring
  rw [hre, hexp, one_mul]
  linear_combination -b p * ha_inv - (a p)⁻¹ * a p * b p * hσ

/-- **Nonlinear PDE for `Bbar` from compatibility**: under `B = b * Bbar`, `a p ≠ 0`, `σ² = 1`,
and `nonautonomousCompatibilitySystem`, `Bbar` satisfies
`Bbar ∂_x Bbar + (∂_x a / a + ∂_x φ) Bbar² + σ (∂_t a / a) Bbar = -B`. -/
theorem nonautonomous_Bbar_pde_of_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a Ω) (hφ : ContDiffOn ℝ 1 φ Ω) (hBbar : ContDiffOn ℝ 1 Bbar Ω)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (ha0 : a p ≠ 0) (hB : B p = b p * Bbar p) :
    Bbar p * partialSnd Bbar p + (partialSnd a p / a p + partialSnd φ p) * Bbar p ^ 2 +
      σ * (partialFst a p / a p) * Bbar p = -B p := by
  have hb := nonautonomous_b_eq_of_compatibility hσ hsys hp ha0
  have hda : DifferentiableAt ℝ (fun y ↦ a (p.1, y)) p.2 := ha.differentiableAt_snd hΩ le_rfl hp
  have hdφ : DifferentiableAt ℝ (fun y ↦ φ (p.1, y)) p.2 := hφ.differentiableAt_snd hΩ le_rfl hp
  have hdB : DifferentiableAt ℝ (fun y ↦ Bbar (p.1, y)) p.2 :=
    hBbar.differentiableAt_snd hΩ le_rfl hp
  have hk_snd : partialSnd (fun q ↦ a q * Real.exp (φ q) * Bbar q) p =
      (partialSnd a p * Real.exp (φ p) + a p * (Real.exp (φ p) * partialSnd φ p)) * Bbar p +
        a p * Real.exp (φ p) * partialSnd Bbar p := by
    rw [partialSnd_mul (hda.mul hdφ.exp) hdB, partialSnd_mul hda hdφ.exp]
    have heφ : partialSnd (fun q ↦ Real.exp (φ q)) p = Real.exp (φ p) * partialSnd φ p := by
      rw [partialSnd_def]
      exact hdφ.hasDerivAt.exp.deriv
    rw [heφ]
  rw [hk_snd] at hb
  have hexp : Real.exp (-φ p) * Real.exp (φ p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hB, hb]
  field_simp [ha0]
  linear_combination
    (-(partialSnd a p * Bbar p ^ 2) - a p * partialSnd φ p * Bbar p ^ 2 -
      a p * partialSnd Bbar p * Bbar p) * hexp

/-- **Counterexample to the verbatim formula for `b` without `a⁻¹`**: for `φ(t, x) = t`,
`a(t, x) = exp(-t / 2)`, `Bbar(t, x) = exp(-t / 2)`, `b(t, x) = 1 / 2`, and `σ = 1`, every
standing assumption holds globally (`a = exp(-φ / 2)`, `nonautonomousCompatibilitySystem`,
`C^∞` regularity), yet at `p = (1, 0)` the verbatim formula `-σ ∂_t a - e^{-φ} a⁻¹ ∂_x k`
evaluates to `(1 / 2) exp(-1 / 2) ≠ 1 / 2 = b(1, 0)`. -/
theorem fgh_verbatim_counterexample :
    let φ : ℝ × ℝ → ℝ := fun q ↦ q.1
    let a : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1 / 2)
    let Bbar : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1 / 2)
    let b : ℝ × ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let σ : ℝ := 1
    let p : ℝ × ℝ := (1, 0)
    (∀ q : ℝ × ℝ, a q = Real.exp (-φ q / 2)) ∧
      nonautonomousCompatibilitySystem a φ b Bbar σ univ ∧
      b p ≠ -σ * partialFst a p -
        Real.exp (-φ p) * (a p)⁻¹ * partialSnd (fun q ↦ a q * Real.exp (φ q) * Bbar q) p := by
  dsimp only
  have hk_eq : (fun q : ℝ × ℝ ↦ Real.exp (-q.1 / 2) * Real.exp q.1 * Real.exp (-q.1 / 2)) =
      fun _ ↦ (1 : ℝ) := by
    ext q
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : -q.1 / 2 + q.1 + -q.1 / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  have hpa : ∀ q : ℝ × ℝ,
      partialFst (fun r : ℝ × ℝ ↦ Real.exp (-r.1 / 2)) q = -(1 / 2) * Real.exp (-q.1 / 2) := by
    intro q
    rw [partialFst_def]
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2)) q.1 := by
      convert ((hasDerivAt_id' q.1).fun_neg.div_const 2) using 1
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2) * Real.exp (-q.1 / 2)) q.1 := by
      convert hlin.exp using 1
      ring
    exact hd.deriv
  refine ⟨fun _ ↦ rfl, ?_, ?_⟩
  · intro q _
    rw [hk_eq, partialFst_const, partialSnd_const, hpa q]
    exact ⟨rfl, by ring⟩
  · rw [hk_eq, partialSnd_const, hpa (1, 0)]
    intro heq
    have hexp1 : Real.exp (-(1 : ℝ) / 2) = Real.exp 0 := by
      rw [Real.exp_zero]
      linarith
    have hzero : (-(1 : ℝ) / 2) = 0 := Real.exp_injective hexp1
    norm_num at hzero

end NonautonomousReduction

/-! ### 2. The Time-Independent Exponential Case (`∂_t φ = 0`) -/

section PtZeroCase

/-- Explicit square-root solution `Bbar(t, x) = √(-2 e^{-φ(t, x)} ∫_{x₀}^x e^{φ(t, y)} B(t, y) dy)`
of the reduced `∂_t φ = 0` PDE on a planar rectangle. -/
noncomputable def ptZeroBbar (φ B : ℝ × ℝ → ℝ) (x₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (-2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y))

/-- Definitional unfolding of `ptZeroBbar`. -/
theorem ptZeroBbar_def (φ B : ℝ × ℝ → ℝ) (x₀ : ℝ) (p : ℝ × ℝ) :
    ptZeroBbar φ B x₀ p =
      Real.sqrt (-2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) := rfl

private lemma hasDerivAt_ptZeroBbar_snd {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {φ B : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (I ×ˢ J)) (hB : ContDiffOn ℝ 1 B (I ×ˢ J))
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hpos : 0 < -2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) :
    HasDerivAt (fun y ↦ ptZeroBbar φ B x₀ (p.1, y))
      ((-partialSnd φ p *
          (-2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) -
          2 * B p) /
        (2 * ptZeroBbar φ B x₀ p)) p.2 := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (φ (p.1, y)) * B (p.1, y)
  have hslice : ContinuousOn (fun y ↦ (p.1, y)) J :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hg_cont : ContinuousOn g J :=
    (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.comp hslice fun y hy ↦ ⟨hp.1, hy⟩)).mul
      (hB.continuousOn.comp hslice fun y hy ↦ ⟨hp.1, hy⟩)
  have hint : HasDerivAt (fun y ↦ ∫ u in x₀..y, g u) (g p.2) p.2 :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (hJc.ordConnected.uIcc_subset hx₀ hp.2)).intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter hJ p.2 hp.2)
      (hg_cont.continuousAt (hJ.mem_nhds hp.2))
  have hφy : HasDerivAt (fun y ↦ φ (p.1, y)) (partialSnd φ p) p.2 :=
    (hφ.differentiableAt_snd (hI.prod hJ) le_rfl hp).hasDerivAt
  have heneg : HasDerivAt (fun y ↦ -2 * Real.exp (-φ (p.1, y)))
      (-2 * (Real.exp (-φ p) * -partialSnd φ p)) p.2 :=
    (hφy.fun_neg.exp).const_mul (-2)
  have hrad : HasDerivAt (fun y ↦ -2 * Real.exp (-φ (p.1, y)) * ∫ u in x₀..y, g u)
      (-partialSnd φ p * (-2 * Real.exp (-φ p) * ∫ u in x₀..p.2, g u) - 2 * B p) p.2 := by
    have hexp : Real.exp (-φ p) * Real.exp (φ p) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine (heneg.fun_mul hint).congr_deriv ?_
    dsimp only [g]
    linear_combination (-2 * B p) * hexp
  have hsqrt := hrad.sqrt (ne_of_gt hpos)
  simpa only [ptZeroBbar_def, g] using hsqrt

/-- **Explicit solution of the reduced `∂_t φ = 0` PDE**: on an open rectangle `I ×ˢ J` with `J`
convex, wherever the radicand of `ptZeroBbar φ B x₀` is positive, `Bbar := ptZeroBbar φ B x₀`
satisfies `Bbar ∂_x Bbar + (1 / 2) ∂_x φ Bbar² = -B`. -/
theorem ptZeroBbar_pde_eq {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {φ B : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (I ×ˢ J)) (hB : ContDiffOn ℝ 1 B (I ×ˢ J))
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hpos : 0 < -2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) :
    ptZeroBbar φ B x₀ p * partialSnd (ptZeroBbar φ B x₀) p +
      (1 / 2) * partialSnd φ p * ptZeroBbar φ B x₀ p ^ 2 = -B p := by
  set R : ℝ := -2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)
  have hps : partialSnd (ptZeroBbar φ B x₀) p =
      (-partialSnd φ p * R - 2 * B p) / (2 * ptZeroBbar φ B x₀ p) :=
    (hasDerivAt_ptZeroBbar_snd hI hJ hJc hφ hB hx₀ hp hpos).deriv
  have hsq : ptZeroBbar φ B x₀ p ^ 2 = R := by
    rw [ptZeroBbar_def]; exact Real.sq_sqrt (le_of_lt hpos)
  have hne : ptZeroBbar φ B x₀ p ≠ 0 := by
    rw [ptZeroBbar_def]; exact ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [hps, hsq]
  field_simp [hne]
  ring

/-- **Compatibility of `ptZeroBbar` in the autonomous subcase**: when `∂_t φ = 0` and `∂_t B = 0`
on an open convex rectangle `I ×ˢ J`, on any subset `Ω ⊆ I ×ˢ J` where the radicand is positive,
`a = exp(-φ / 2)`, `Bbar = ptZeroBbar φ B x₀`, and
`b = -((1 / 2) ∂_x φ · Bbar + ∂_x Bbar)` satisfy both `nonautonomousCompatibilitySystem` and
`B = b * Bbar`. -/
theorem ptZeroBbar_compatibility {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {φ B : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (I ×ˢ J)) (hB : ContDiffOn ℝ 1 B (I ×ˢ J))
    (hφt : ∀ q ∈ I ×ˢ J, partialFst φ q = 0) (hBt : ∀ q ∈ I ×ˢ J, partialFst B q = 0)
    {x₀ σ : ℝ} (hx₀ : x₀ ∈ J) (hσ : σ ^ 2 = 1)
    {Ω : Set (ℝ × ℝ)} (hΩsub : Ω ⊆ I ×ˢ J)
    (hpos : ∀ p ∈ Ω,
      0 < -2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) :
    nonautonomousCompatibilitySystem
        (fun q ↦ Real.exp (-φ q / 2)) φ
        (fun q ↦ -((1 / 2) * partialSnd φ q * ptZeroBbar φ B x₀ q +
          partialSnd (ptZeroBbar φ B x₀) q))
        (ptZeroBbar φ B x₀) σ Ω ∧
      ∀ p ∈ Ω,
        B p = -((1 / 2) * partialSnd φ p * ptZeroBbar φ B x₀ p +
          partialSnd (ptZeroBbar φ B x₀) p) * ptZeroBbar φ B x₀ p := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpR : p ∈ I ×ˢ J := hΩsub hp
    have hconst_k :
        (fun t ↦ Real.exp (-φ (t, p.2) / 2) * Real.exp (φ (t, p.2)) *
          ptZeroBbar φ B x₀ (t, p.2)) =ᶠ[𝓝 p.1]
        fun _ ↦ Real.exp (-φ p / 2) * Real.exp (φ p) * ptZeroBbar φ B x₀ p := by
      filter_upwards [hI.mem_nhds hpR.1] with t ht
      have hφeq : φ (t, p.2) = φ p :=
        eq_of_partialFst_eq_zero hI hIc hJ hφ hφt ht hpR.1 hpR.2
      have hint_eq : (∫ y in x₀..p.2, Real.exp (φ (t, y)) * B (t, y)) =
          ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        have hyJ : y ∈ J := hJc.ordConnected.uIcc_subset hx₀ hpR.2 hy
        rw [eq_of_partialFst_eq_zero hI hIc hJ hφ hφt ht hpR.1 hyJ,
          eq_of_partialFst_eq_zero hI hIc hJ hB hBt ht hpR.1 hyJ]
      rw [ptZeroBbar_def, ptZeroBbar_def, hφeq, hint_eq]
    have hfst_k : partialFst
        (fun q ↦ Real.exp (-φ q / 2) * Real.exp (φ q) * ptZeroBbar φ B x₀ q) p = 0 := by
      rw [partialFst_def, hconst_k.deriv_eq, deriv_const]
    have hφy : HasDerivAt (fun y ↦ φ (p.1, y)) (partialSnd φ p) p.2 :=
      (hφ.differentiableAt_snd (hI.prod hJ) le_rfl hpR).hasDerivAt
    have hBy : HasDerivAt (fun y ↦ ptZeroBbar φ B x₀ (p.1, y))
        (partialSnd (ptZeroBbar φ B x₀) p) p.2 := by
      have hd := hasDerivAt_ptZeroBbar_snd hI hJ hJc hφ hB hx₀ hpR (hpos p hp)
      rwa [partialSnd_def, hd.deriv]
    have hexp_half : ∀ q : ℝ × ℝ,
        Real.exp (-φ q / 2) * Real.exp (φ q) = Real.exp (φ q / 2) := fun q ↦ by
      rw [← Real.exp_add]; congr 1; ring
    have hsnd_k : partialSnd
        (fun q ↦ Real.exp (-φ q / 2) * Real.exp (φ q) * ptZeroBbar φ B x₀ q) p =
        Real.exp (φ p / 2) *
          ((1 / 2) * partialSnd φ p * ptZeroBbar φ B x₀ p +
            partialSnd (ptZeroBbar φ B x₀) p) := by
      have hfun : (fun y ↦ Real.exp (-φ (p.1, y) / 2) * Real.exp (φ (p.1, y)) *
            ptZeroBbar φ B x₀ (p.1, y)) =
          fun y ↦ Real.exp (φ (p.1, y) / 2) * ptZeroBbar φ B x₀ (p.1, y) := by
        ext y; rw [hexp_half]
      rw [partialSnd_def, hfun, (((hφy.div_const 2).exp).fun_mul hBy).deriv]
      ring
    have hfst_a : partialFst (fun q ↦ Real.exp (-φ q / 2)) p = 0 := by
      have hφt_d : HasDerivAt (fun t ↦ φ (t, p.2)) (partialFst φ p) p.1 :=
        (hφ.differentiableAt_fst (hI.prod hJ) le_rfl hpR).hasDerivAt
      rw [partialFst_def, ((hφt_d.fun_neg.div_const 2).exp).deriv, hφt p hpR]
      ring
    refine ⟨hfst_k, ?_⟩
    rw [hsnd_k, hfst_a, zero_add, ← hexp_half p]
    linear_combination
      -(Real.exp (-φ p / 2) * Real.exp (φ p) *
        ((1 / 2) * partialSnd φ p * ptZeroBbar φ B x₀ p +
          partialSnd (ptZeroBbar φ B x₀) p)) * hσ
  · have hpde := ptZeroBbar_pde_eq hI hJ hJc hφ hB hx₀ (hΩsub hp) (hpos p hp)
    linear_combination hpde

/-- **Witness refuting the verbatim intermediate formulas in the `∂_t φ = 0` derivation**: for
`φ(t, x) = 2 x`, `B(t, x) = -1`, `x₀ = 0`, `a(t, x) = exp(-x)`, and the exact Jacobi solution
`x(t) = t` on `(0, ∞)`, at `p = (0, (1 / 2) log (4 / 3))`:
1. `x` solves `IsJacobiSolOn φ B x (Ioi 0)` and the true coefficient is `b(p) = -2`.
2. The verbatim formula without the minus sign evaluates to `+2 ≠ -2`.
3. The verbatim formula omitting `Bbar` evaluates to `-5 / 2 ≠ -2`.
4. The corresponding exponential-factor expression has nonzero time derivative at
   `t₀ = (1 / 2) log (4 / 3)` along `x(t) = t`, so it is not constant on `(0, ∞)`. -/
theorem ptZero_intermediate_errata_witness :
    let φ : ℝ × ℝ → ℝ := fun q ↦ 2 * q.2
    let B : ℝ × ℝ → ℝ := fun _ ↦ (-1 : ℝ)
    let a : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.2)
    let Bbar : ℝ × ℝ → ℝ := ptZeroBbar φ B 0
    let k : ℝ × ℝ → ℝ := fun q ↦ a q * Real.exp (φ q) * Bbar q
    let bTrue : ℝ × ℝ → ℝ := fun q ↦ -((1 / 2) * partialSnd φ q * Bbar q + partialSnd Bbar q)
    let t₀ : ℝ := (1 / 2) * Real.log (4 / 3)
    let p : ℝ × ℝ := (0, t₀)
    let x : ℝ → ℝ := fun t ↦ t
    let Iverb : ℝ → ℝ := fun t ↦
      (deriv x t + Bbar (t, x t)) * Real.exp (φ (t, x t) / 2) *
        Real.exp (-∫ τ in t₀..t, ((1 / 2) * partialSnd φ (τ, x τ) + partialSnd Bbar (τ, x τ)))
    IsJacobiSolOn φ B x (Ioi 0) ∧
      bTrue p ≠ Real.exp (-φ p) * (a p)⁻¹ * partialSnd k p ∧
      bTrue p ≠ -(1 / 2) * partialSnd φ p - partialSnd Bbar p ∧
      deriv Iverb t₀ ≠ 0 := by
  intro φ B a Bbar k bTrue t₀ p x Iverb
  have ht₀_pos : 0 < t₀ := by
    have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    dsimp only [t₀]; linarith
  have hBbar_eq : ∀ q : ℝ × ℝ, Bbar q = Real.sqrt (1 - Real.exp (-2 * q.2)) := by
    intro q
    rw [show Bbar q = ptZeroBbar φ B 0 q from rfl, ptZeroBbar_def]
    have hint : (∫ y in (0 : ℝ)..q.2, Real.exp (2 * y) * (-1 : ℝ)) =
        -(1 / 2) * (Real.exp (2 * q.2) - 1) := by
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) q.2,
          HasDerivAt (fun u : ℝ ↦ -(1 / 2) * Real.exp (2 * u))
            (Real.exp (2 * y) * (-1 : ℝ)) y := fun y _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 y := by
          simpa using (hasDerivAt_id y).const_mul 2
        convert (hlin.exp.const_mul (-(1 / 2))) using 1; ring
      have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (2 * y) * (-1 : ℝ)) (Set.uIcc 0 q.2) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      simp only [mul_zero, Real.exp_zero]; ring
    dsimp only [φ, B]
    rw [hint]
    congr 1
    have hexp : Real.exp (-(2 * q.2)) * Real.exp (2 * q.2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show -(2 * q.2) = -2 * q.2 by ring] at hexp ⊢
    linear_combination hexp
  have hpos_of_pos : ∀ y : ℝ, 0 < y → 0 < 1 - Real.exp (-2 * y) := fun y hy ↦ by
    have hlt : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hBbar_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * u)))
        (Real.exp (-2 * y) / Real.sqrt (1 - Real.exp (-2 * y))) y := fun y hy ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) y := by
      simpa using (hasDerivAt_id y).const_mul (-2)
    have hrad : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-2 * u)) (2 * Real.exp (-2 * y)) y := by
      convert (hasDerivAt_const y (1 : ℝ)).fun_sub hlin.exp using 1; ring
    convert hrad.sqrt (ne_of_gt (hpos_of_pos y hy)) using 1; ring
  have hps_φ : ∀ q : ℝ × ℝ, partialSnd φ q = 2 := fun q ↦ by
    rw [partialSnd_def]
    exact (by simpa using (hasDerivAt_id q.2).const_mul 2 :
      HasDerivAt (fun y : ℝ ↦ 2 * y) 2 q.2).deriv
  have hps_Bbar : ∀ q : ℝ × ℝ, 0 < q.2 →
      partialSnd Bbar q = Real.exp (-2 * q.2) / Real.sqrt (1 - Real.exp (-2 * q.2)) := by
    intro q hq
    rw [partialSnd_def, show (fun y : ℝ ↦ Bbar (q.1, y)) =
      fun y ↦ Real.sqrt (1 - Real.exp (-2 * y)) from funext fun y ↦ hBbar_eq (q.1, y)]
    exact (hBbar_deriv q.2 hq).deriv
  have hexp_t₀ : Real.exp (-2 * t₀) = 3 / 4 := by
    rw [show -2 * t₀ = -Real.log (4 / 3) by dsimp only [t₀]; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hsqrt_t₀ : Real.sqrt (1 - Real.exp (-2 * t₀)) = 1 / 2 := by
    rw [hexp_t₀, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBbar_val : ∀ s : ℝ, Bbar (s, t₀) = 1 / 2 := fun s ↦ by
    rw [hBbar_eq (s, t₀), hsqrt_t₀]
  have hps_Bbar_val : ∀ s : ℝ, partialSnd Bbar (s, t₀) = 3 / 2 := fun s ↦ by
    rw [hps_Bbar (s, t₀) ht₀_pos, hsqrt_t₀, hexp_t₀]; norm_num
  have hbTrue_p : bTrue p = -2 := by
    dsimp only [bTrue, p]
    rw [hps_φ (0, t₀), hBbar_val 0, hps_Bbar_val 0]; norm_num
  have hdx_eq : ∀ s : ℝ, deriv x s = 1 := fun s ↦ (hasDerivAt_id s).deriv
  have hjac : IsJacobiSolOn φ B x (Ioi 0) := by
    refine ⟨contDiffOn_id, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, show deriv x = fun _ : ℝ ↦ (1 : ℝ) from funext hdx_eq,
      deriv_const, hps_φ (t, x t), partialFst_def]
    dsimp only [φ, B]; rw [deriv_const]; norm_num
  have hps_k_p : Real.exp (-φ p) * (a p)⁻¹ * partialSnd k p = 2 := by
    have hk_fun : (fun y : ℝ ↦ k (0, y)) =
        fun y ↦ Real.exp y * Real.sqrt (1 - Real.exp (-2 * y)) := by
      ext y; dsimp only [k, a, φ]; rw [hBbar_eq (0, y), ← Real.exp_add]; congr 2; ring
    have hpsk : partialSnd k p =
        Real.exp t₀ * Real.sqrt (1 - Real.exp (-2 * t₀)) +
          Real.exp t₀ * (Real.exp (-2 * t₀) / Real.sqrt (1 - Real.exp (-2 * t₀))) := by
      rw [partialSnd_def, hk_fun]
      exact ((Real.hasDerivAt_exp t₀).fun_mul (hBbar_deriv t₀ ht₀_pos)).deriv
    rw [hpsk, hsqrt_t₀, hexp_t₀]
    dsimp only [φ, a, p]
    have hcancel : Real.exp (-(2 * t₀)) * (Real.exp (-t₀))⁻¹ * Real.exp t₀ = 1 := by
      rw [Real.exp_neg t₀, inv_inv, ← Real.exp_add, ← Real.exp_add,
        show -(2 * t₀) + t₀ + t₀ = 0 by ring, Real.exp_zero]
    linear_combination 2 * hcancel
  have hIverb_deriv : HasDerivAt Iverb (-(3 / 4) * Real.exp t₀) t₀ := by
    have hcont : ContinuousOn
        (fun τ : ℝ ↦ (1 / 2) * partialSnd φ (τ, x τ) + partialSnd Bbar (τ, x τ)) (Ioi 0) := by
      have hexp_c : ContinuousOn (fun τ : ℝ ↦ Real.exp (-2 * τ)) (Ioi 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      refine ((continuousOn_const (c := (1 : ℝ))).add (hexp_c.div
        ((continuousOn_const (c := (1 : ℝ))).sub hexp_c).sqrt
        fun τ hτ ↦ ne_of_gt (Real.sqrt_pos.mpr (hpos_of_pos τ hτ)))).congr fun τ hτ ↦ ?_
      rw [hps_φ (τ, x τ), hps_Bbar (τ, x τ) hτ]
      dsimp only [x, Pi.add_apply, Pi.div_apply, Pi.sub_apply]; ring
    have hint_d : HasDerivAt
        (fun t ↦ ∫ τ in t₀..t, ((1 / 2) * partialSnd φ (τ, x τ) + partialSnd Bbar (τ, x τ)))
        (5 / 2) t₀ := by
      have h := intervalIntegral.integral_hasDerivAt_right
        ((hcont.mono ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset ht₀_pos
          ht₀_pos)).intervalIntegrable)
        (hcont.stronglyMeasurableAtFilter isOpen_Ioi t₀ ht₀_pos)
        (hcont.continuousAt (isOpen_Ioi.mem_nhds ht₀_pos))
      refine h.congr_deriv ?_
      rw [hps_φ (t₀, x t₀), hps_Bbar_val t₀]; norm_num
    have hBbar_t : HasDerivAt (fun t : ℝ ↦ Bbar (t, x t)) (3 / 2) t₀ := by
      rw [show (fun t : ℝ ↦ Bbar (t, x t)) = fun t ↦ Real.sqrt (1 - Real.exp (-2 * t)) from
        funext fun t ↦ hBbar_eq (t, t)]
      convert hBbar_deriv t₀ ht₀_pos using 1
      rw [hsqrt_t₀, hexp_t₀]; norm_num
    have hfac1 : HasDerivAt (fun t : ℝ ↦ (deriv x t + Bbar (t, x t)) * Real.exp (φ (t, x t) / 2))
        (3 * Real.exp t₀) t₀ := by
      have hfun : (fun t : ℝ ↦ (deriv x t + Bbar (t, x t)) * Real.exp (φ (t, x t) / 2)) =
          fun t ↦ (1 + Bbar (t, x t)) * Real.exp t := by
        ext t; rw [hdx_eq t]; dsimp only [φ, x]; congr 2; ring
      rw [hfun]
      convert (hBbar_t.const_add 1).fun_mul (Real.hasDerivAt_exp t₀) using 1
      rw [hBbar_val t₀]; ring
    have hfac2 : HasDerivAt
        (fun t : ℝ ↦
          Real.exp (-∫ τ in t₀..t, ((1 / 2) * partialSnd φ (τ, x τ) + partialSnd Bbar (τ, x τ))))
        (-(5 / 2)) t₀ := by
      simpa using hint_d.fun_neg.exp
    have hval1 : (deriv x t₀ + Bbar (t₀, x t₀)) * Real.exp (φ (t₀, x t₀) / 2) =
        (3 / 2) * Real.exp t₀ := by
      rw [hdx_eq t₀, hBbar_val t₀]; dsimp only [φ, x]
      rw [show 2 * t₀ / 2 = t₀ by ring]; ring
    refine (hfac1.fun_mul hfac2).congr_deriv ?_
    simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, hval1]
    ring
  refine ⟨hjac, ?_, ?_, ?_⟩
  · rw [hbTrue_p, hps_k_p]; norm_num
  · rw [hbTrue_p, hps_φ p, hps_Bbar_val 0]; norm_num
  · rw [hIverb_deriv.deriv]; exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)

private lemma isJacobiSolOn_cubic :
    IsJacobiSolOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun q : ℝ × ℝ ↦ -q.1)
      (fun t : ℝ ↦ t ^ 3 / 6) univ := by
  have hdx : deriv (fun t : ℝ ↦ t ^ 3 / 6) = fun t : ℝ ↦ t ^ 2 / 2 := by
    ext t
    exact (show HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring).deriv
  have hddx : deriv (deriv (fun t : ℝ ↦ t ^ 3 / 6)) = fun t : ℝ ↦ t := by
    rw [hdx]; ext t
    exact (show HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring).deriv
  refine ⟨((contDiff_id.pow 3).div_const 6).contDiffOn, fun t _ ↦ ?_⟩
  rw [jacobiResidual_def, hddx, partialSnd_const, partialFst_const]
  ring

/-- **Counterexample to the verbatim square-root identity in the `∂_t φ = 0` proof**: for `φ = 0`,
`B(t, x) = -t`, `λ(t, x) = t x`, and the exact Jacobi solution `x(t) = t³ / 6` with `x₀ = 0` and
`t₀ = 0`, at `t = 1` we have `ptZeroBbar φ B 0 (1, x 1)² = 1 / 3` whereas
`2 e^{-φ} (λ(1, x 1) - ∫_0^1 ∂_t λ(τ, x τ) dτ) = 1 / 4`. -/
theorem ptZero_lol_verbatim_counterexample :
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let B : ℝ × ℝ → ℝ := fun q ↦ -q.1
    let lam : ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2
    let x : ℝ → ℝ := fun t ↦ t ^ 3 / 6
    IsJacobiSolOn φ B x univ ∧
      (∀ q : ℝ × ℝ, partialFst φ q = 0 ∧ partialSnd lam q = -Real.exp (φ q) * B q) ∧
      ptZeroBbar φ B 0 (1, x 1) ^ 2 ≠
        2 * Real.exp (-φ (1, x 1)) *
          (lam (1, x 1) - ∫ τ in (0 : ℝ)..1, partialFst lam (τ, x τ)) := by
  intro φ B lam x
  have hpf_lam : ∀ q : ℝ × ℝ, partialFst lam q = q.2 := fun q ↦ by
    rw [partialFst_def]
    exact (by simpa using (hasDerivAt_id q.1).mul_const q.2 :
      HasDerivAt (fun t : ℝ ↦ t * q.2) q.2 q.1).deriv
  have hps_lam : ∀ q : ℝ × ℝ, partialSnd lam q = q.1 := fun q ↦ by
    rw [partialSnd_def]
    exact (by simpa using (hasDerivAt_id q.2).const_mul q.1 :
      HasDerivAt (fun y : ℝ ↦ q.1 * y) q.1 q.2).deriv
  have hlhs : ptZeroBbar φ B 0 (1, x 1) ^ 2 = 1 / 3 := by
    rw [ptZeroBbar_def]
    dsimp only [φ, B, x]
    have hint : (∫ y in (0 : ℝ)..(1 : ℝ) ^ 3 / 6, Real.exp 0 * (-1 : ℝ)) = -(1 / 6) := by
      simp [intervalIntegral.integral_const]
    rw [hint, show -2 * Real.exp (-0) * -(1 / 6 : ℝ) = 1 / 3 by simp; norm_num,
      Real.sq_sqrt (by norm_num)]
  have hrhs : 2 * Real.exp (-φ (1, x 1)) *
      (lam (1, x 1) - ∫ τ in (0 : ℝ)..1, partialFst lam (τ, x τ)) = 1 / 4 := by
    have hcongr : (∫ τ in (0 : ℝ)..1, partialFst lam (τ, x τ)) =
        ∫ τ in (0 : ℝ)..1, τ ^ 3 / 6 :=
      intervalIntegral.integral_congr fun τ _ ↦ hpf_lam (τ, x τ)
    have hint2 : (∫ τ in (0 : ℝ)..1, τ ^ 3 / 6) = 1 / 24 := by
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (τ ^ 3 / 6) τ := fun τ _ ↦ by
        convert (hasDerivAt_pow 4 τ).div_const 24 using 1; ring
      have hcont : ContinuousOn (fun τ : ℝ ↦ τ ^ 3 / 6) (Set.uIcc 0 1) :=
        ((continuous_id.pow 3).div_const 6).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      norm_num
    rw [hcongr, hint2]
    dsimp only [φ, lam, x]
    simp; norm_num
  refine ⟨isJacobiSolOn_cubic, fun q ↦ ⟨partialFst_const 0 q, ?_⟩, ?_⟩
  · rw [hps_lam q]; dsimp only [φ, B]; simp
  · rw [hlhs, hrhs]; norm_num

/-- Nonlocal constant functional in the `∂_t φ = 0` case under the `+e^φ B` convention
(`∂_x λ = e^φ B`), matching the Painlevé–Gambier IV and XX applications:
`(1 / 2) x'(t)² exp(φ(t, x(t))) + λ(t, x(t)) - ∫_{t₀}^t ∂_t λ(τ, x(τ)) dτ`. -/
noncomputable def nonautonomousPtZeroIntegral (φ lam : ℝ × ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ t : ℝ) : ℝ :=
  (1 / 2) * deriv x t ^ 2 * Real.exp (φ (t, x t)) + lam (t, x t) -
    ∫ τ in t₀..t, partialFst lam (τ, x τ)

/-- Definitional unfolding of `nonautonomousPtZeroIntegral`. -/
theorem nonautonomousPtZeroIntegral_def (φ lam : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    nonautonomousPtZeroIntegral φ lam x t₀ t =
      (1 / 2) * deriv x t ^ 2 * Real.exp (φ (t, x t)) + lam (t, x t) -
        ∫ τ in t₀..t, partialFst lam (τ, x τ) := rfl

/-- Nonlocal constant functional in the `∂_t φ = 0` case under the `-e^φ B` convention
(`∂_x λ = -e^φ B`), matching the autonomy-criterion convention:
`(1 / 2) x'(t)² exp(φ(t, x(t))) - λ(t, x(t)) + ∫_{t₀}^t ∂_t λ(τ, x(τ)) dτ`. -/
noncomputable def nonautonomousPtZeroIntegralNeg (φ lam : ℝ × ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ t : ℝ) : ℝ :=
  (1 / 2) * deriv x t ^ 2 * Real.exp (φ (t, x t)) - lam (t, x t) +
    ∫ τ in t₀..t, partialFst lam (τ, x τ)

/-- Definitional unfolding of `nonautonomousPtZeroIntegralNeg`. -/
theorem nonautonomousPtZeroIntegralNeg_def (φ lam : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    nonautonomousPtZeroIntegralNeg φ lam x t₀ t =
      (1 / 2) * deriv x t ^ 2 * Real.exp (φ (t, x t)) - lam (t, x t) +
        ∫ τ in t₀..t, partialFst lam (τ, x τ) := rfl

/-- **Counterexample to the verbatim mixed-sign pairing**: for `φ = 0`, `B = -1`, `λ(t, x) = x`,
and the exact Jacobi solution `x(t) = t² / 2`, we have `∂_t φ = 0` and `∂_x λ = -e^φ B`, yet
`nonautonomousPtZeroIntegral φ lam x 0 0 = 0 ≠ 1 = nonautonomousPtZeroIntegral φ lam x 0 1`. -/
theorem nonautonomousPtZeroIntegral_verbatim_counterexample :
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let B : ℝ × ℝ → ℝ := fun _ ↦ (-1 : ℝ)
    let lam : ℝ × ℝ → ℝ := fun q ↦ q.2
    let x : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    IsJacobiSolOn φ B x univ ∧
      (∀ q : ℝ × ℝ, partialFst φ q = 0 ∧ partialSnd lam q = -Real.exp (φ q) * B q) ∧
      nonautonomousPtZeroIntegral φ lam x 0 0 ≠ nonautonomousPtZeroIntegral φ lam x 0 1 := by
  intro φ B lam x
  have hdx : deriv x = fun t : ℝ ↦ t := by
    ext t
    exact (show HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring).deriv
  have hddx : deriv (deriv x) = fun _ : ℝ ↦ (1 : ℝ) := by
    rw [hdx]; ext t; exact (hasDerivAt_id t).deriv
  have hjac : IsJacobiSolOn φ B x univ := by
    refine ⟨((contDiff_id.pow 2).div_const 2).contDiffOn, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, hddx, partialSnd_const, partialFst_const]
    dsimp only [B]; norm_num
  refine ⟨hjac, fun q ↦ ⟨partialFst_const 0 q, ?_⟩, ?_⟩
  · rw [partialSnd_snd]; dsimp only [φ, B]; simp
  · rw [nonautonomousPtZeroIntegral_def, nonautonomousPtZeroIntegral_def, hdx]
    simp [φ, lam, x]
    norm_num

/-- **Pointwise derivative identity for `nonautonomousPtZeroIntegral`**: when `φ, λ` are `C¹` on
open `Ω` with `∂_t φ = 0` and `∂_x λ = e^φ B`, along any `C²` curve `x` on open convex `J`
mapping into `Ω`, the time derivative of `nonautonomousPtZeroIntegral φ lam x t₀` at `t ∈ J` is
`x'(t) exp(φ(t, x(t))) jacobiResidual φ B x t`. -/
theorem hasDerivAt_nonautonomousPtZeroIntegral {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B lam : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hlam : ContDiffOn ℝ 1 lam Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p = 0)
    (hlamx : ∀ p ∈ Ω, partialSnd lam p = Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (nonautonomousPtZeroIntegral φ lam x t₀)
      (deriv x t * Real.exp (φ (t, x t)) * jacobiResidual φ B x t) t := by
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hφt_d := hasDerivAt_comp_graph_real hΩ hφ (hmap t ht) hx1
  have hlamt_d := hasDerivAt_comp_graph_real hΩ hlam (hmap t ht) hx1
  have hsq : HasDerivAt (fun s ↦ (1 / 2) * deriv x s ^ 2)
      ((1 / 2) * (2 * deriv x t * deriv (deriv x) t)) t := by
    convert (hx2.fun_pow 2).const_mul (1 / 2) using 1; ring
  have hpf_cont : ContinuousOn (fun s ↦ partialFst lam (s, x s)) J :=
    (hlam.partialFst (n := 0) hΩ).continuousOn.comp
      (continuous_id.continuousOn.prodMk hx.continuousOn) hmap
  have hint : HasDerivAt (fun s ↦ ∫ τ in t₀..s, partialFst lam (τ, x τ))
      (partialFst lam (t, x t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hpf_cont.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hpf_cont.stronglyMeasurableAtFilter hJ t ht)
      (hpf_cont.continuousAt (hJ.mem_nhds ht))
  have htot := ((hsq.fun_mul hφt_d.exp).fun_add hlamt_d).fun_sub hint
  have hfun : (fun s ↦ (1 / 2) * deriv x s ^ 2 * Real.exp (φ (s, x s)) + lam (s, x s) -
        ∫ τ in t₀..s, partialFst lam (τ, x τ)) =
      nonautonomousPtZeroIntegral φ lam x t₀ :=
    funext fun s ↦ (nonautonomousPtZeroIntegral_def φ lam x t₀ s).symm
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  rw [jacobiResidual_def, hφt (t, x t) (hmap t ht), hlamx (t, x t) (hmap t ht)]
  ring

/-- **Conservation of `nonautonomousPtZeroIntegral` (repaired `+e^φ B` convention)**: when `φ, λ`
are `C¹` on open `Ω` with `∂_t φ = 0` and `∂_x λ = e^φ B`, along any Jacobi solution `x` on open
convex `J` mapping into `Ω`, `nonautonomousPtZeroIntegral φ lam x t₀` is constant on `J`. -/
theorem nonautonomousPtZeroIntegral_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B lam : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hlam : ContDiffOn ℝ 1 lam Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p = 0)
    (hlamx : ∀ p ∈ Ω, partialSnd lam p = Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    nonautonomousPtZeroIntegral φ lam x t₀ t₁ = nonautonomousPtZeroIntegral φ lam x t₀ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (nonautonomousPtZeroIntegral φ lam x t₀) 0 t := fun t ht ↦ by
    have h := hasDerivAt_nonautonomousPtZeroIntegral hΩ hφ hlam hφt hlamx hJ hJc hsol.1 hmap ht₀ ht
    rwa [hsol.2 t ht, mul_zero] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Pointwise derivative identity for `nonautonomousPtZeroIntegralNeg`**: when `φ, λ` are `C¹` on
open `Ω` with `∂_t φ = 0` and `∂_x λ = -e^φ B`, along any `C²` curve `x` on open convex `J`
mapping into `Ω`, the time derivative of `nonautonomousPtZeroIntegralNeg φ lam x t₀` at `t ∈ J` is
`x'(t) exp(φ(t, x(t))) jacobiResidual φ B x t`. -/
theorem hasDerivAt_nonautonomousPtZeroIntegralNeg {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B lam : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hlam : ContDiffOn ℝ 1 lam Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p = 0)
    (hlamx : ∀ p ∈ Ω, partialSnd lam p = -Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (nonautonomousPtZeroIntegralNeg φ lam x t₀)
      (deriv x t * Real.exp (φ (t, x t)) * jacobiResidual φ B x t) t := by
  have hd := hasDerivAt_nonautonomousPtZeroIntegral hΩ (B := B) hφ hlam.neg hφt
    (fun p hp ↦ by rw [partialSnd_neg, hlamx p hp]; ring) hJ hJc hx hmap ht₀ ht
  have heq : nonautonomousPtZeroIntegral φ (fun q ↦ -lam q) x t₀ =
      nonautonomousPtZeroIntegralNeg φ lam x t₀ := by
    ext s
    rw [nonautonomousPtZeroIntegral_def, nonautonomousPtZeroIntegralNeg_def]
    simp only [partialFst_neg, intervalIntegral.integral_neg]
    ring
  rwa [heq] at hd

/-- **Conservation of `nonautonomousPtZeroIntegralNeg` (repaired `-e^φ B` convention)**: when
`φ, λ` are `C¹` on open `Ω` with `∂_t φ = 0` and `∂_x λ = -e^φ B`, along any Jacobi solution `x`
on open convex `J` mapping into `Ω`, `nonautonomousPtZeroIntegralNeg φ lam x t₀` is constant on
`J`. -/
theorem nonautonomousPtZeroIntegralNeg_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B lam : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hlam : ContDiffOn ℝ 1 lam Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p = 0)
    (hlamx : ∀ p ∈ Ω, partialSnd lam p = -Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    nonautonomousPtZeroIntegralNeg φ lam x t₀ t₁ =
      nonautonomousPtZeroIntegralNeg φ lam x t₀ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (nonautonomousPtZeroIntegralNeg φ lam x t₀) 0 t := fun t ht ↦ by
    have h := hasDerivAt_nonautonomousPtZeroIntegralNeg hΩ hφ hlam hφt hlamx hJ hJc hsol.1 hmap
      ht₀ ht
    rwa [hsol.2 t ht, mul_zero] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Autonomy criterion for local first integrals**: on an open rectangle `I ×ˢ J`, if `φ, B` are
`C¹`, `λ` is `C²`, `∂_t φ = 0`, `∂_x λ = -e^φ B`, and `∂_t λ(t, x) = ψ'(t)` depends only on `t`,
then `∂_t B = 0` on `I ×ˢ J`. Moreover, when `I` is convex, `ψ` is `C¹` on `I`, `t₀, t ∈ I`, and
`x` maps `[t₀, t]` into `J`, the nonlocal integral reduces to the local expression
`(1 / 2) x'(t)² exp(φ(t, x(t))) - λ(t, x(t)) + ψ(t) - ψ(t₀)`. -/
theorem partialFst_B_eq_zero_of_partialFst_lam_eq {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) {φ B lam : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (I ×ˢ J)) (hB : ContDiffOn ℝ 1 B (I ×ˢ J))
    (hlam : ContDiffOn ℝ 2 lam (I ×ˢ J))
    (hφt : ∀ p ∈ I ×ˢ J, partialFst φ p = 0)
    (hlamx : ∀ p ∈ I ×ˢ J, partialSnd lam p = -Real.exp (φ p) * B p)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ I)
    (hlamt : ∀ p ∈ I ×ˢ J, partialFst lam p = deriv ψ p.1) :
    (∀ p ∈ I ×ˢ J, partialFst B p = 0) ∧
      ∀ {x : ℝ → ℝ} {t₀ t : ℝ}, t₀ ∈ I → t ∈ I → (∀ τ ∈ Set.uIcc t₀ t, x τ ∈ J) →
        nonautonomousPtZeroIntegralNeg φ lam x t₀ t =
          (1 / 2) * deriv x t ^ 2 * Real.exp (φ (t, x t)) - lam (t, x t) + ψ t - ψ t₀ := by
  have hΩ : IsOpen (I ×ˢ J) := hI.prod hJ
  refine ⟨fun p hp ↦ ?_, fun {x t₀ t} ht₀ ht hxJ ↦ ?_⟩
  · have hschwarz := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hlam hp
    have hrhs : partialSnd (partialFst lam) p = 0 := by
      rw [partialSnd_congrOn hΩ hp hlamt, partialSnd_comp_fst]
    have hlhs : partialFst (partialSnd lam) p = -Real.exp (φ p) * partialFst B p := by
      rw [partialFst_congrOn hΩ hp hlamx]
      have hdφ := hφ.differentiableAt_fst hΩ le_rfl hp
      have hdB := hB.differentiableAt_fst hΩ le_rfl hp
      rw [partialFst_mul hdφ.exp.neg hdB]
      have hnege : partialFst (fun q ↦ -Real.exp (φ q)) p = 0 := by
        rw [partialFst_neg, partialFst_def, hdφ.hasDerivAt.exp.deriv, ← partialFst_def, hφt p hp]
        ring
      rw [hnege, zero_mul, zero_add]
    have h0 : -Real.exp (φ p) * partialFst B p = 0 := by rw [← hlhs, hschwarz, hrhs]
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _))
  · have hsub : Set.uIcc t₀ t ⊆ I := hIc.ordConnected.uIcc_subset ht₀ ht
    have hcongr : (∫ τ in t₀..t, partialFst lam (τ, x τ)) = ∫ τ in t₀..t, deriv ψ τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ hlamt (τ, x τ) ⟨hsub hτ, hxJ τ hτ⟩
    have hψ_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt ψ (deriv ψ τ) τ := fun τ hτ ↦
      ((hψ.contDiffAt (hI.mem_nhds (hsub hτ))).differentiableAt one_ne_zero).hasDerivAt
    have hψ_cont : ContinuousOn (deriv ψ) I := by
      refine ((hψ.continuousOn_fderiv_of_isOpen hI le_rfl).clm_apply
        (continuousOn_const (c := (1 : ℝ)))).congr fun s hs ↦ ?_
      have hfd := ((hψ.contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hfd.comp_hasDerivAt s (hasDerivAt_id s)).deriv.symm
    have hint : (∫ τ in t₀..t, deriv ψ τ) = ψ t - ψ t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hψ_cont.mono hsub).intervalIntegrable
    rw [nonautonomousPtZeroIntegralNeg_def, hcongr, hint]
    ring

end PtZeroCase

/-! ### 3. Non-Autonomous Painlevé–Gambier IV and XX Applications -/

section PainleveGambier

/-- Pointwise residual `x''(t) - (6 x(t)² + t)` of the non-autonomous Painlevé–Gambier IV
equation. -/
noncomputable def painleveIVResidual (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t - (6 * x t ^ 2 + t)

/-- Definitional unfolding of `painleveIVResidual`. -/
theorem painleveIVResidual_def (x : ℝ → ℝ) (t : ℝ) :
    painleveIVResidual x t = deriv (deriv x) t - (6 * x t ^ 2 + t) := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a `C²` solution of the Painlevé–Gambier IV equation on
`J : Set ℝ`. -/
def IsPainleveIVSolOn (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, painleveIVResidual x t = 0

/-- Characterizes `IsPainleveIVSolOn` in terms of `C²` regularity and pointwise vanishing of
`painleveIVResidual`. -/
@[simp, grind =]
theorem isPainleveIVSolOn_iff (x : ℝ → ℝ) (J : Set ℝ) :
    IsPainleveIVSolOn x J ↔ ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, painleveIVResidual x t = 0 :=
  Iff.rfl

/-- Nonlocal constant `(1 / 2) x'(t)² - 2 x(t)³ - x(t) t + ∫_{t₀}^t x(τ) dτ` associated to the
Painlevé–Gambier IV equation. -/
noncomputable def painleveIVNonlocalConst (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / 2) * deriv x t ^ 2 - 2 * x t ^ 3 - x t * t + ∫ τ in t₀..t, x τ

/-- Definitional unfolding of `painleveIVNonlocalConst`. -/
theorem painleveIVNonlocalConst_def (x : ℝ → ℝ) (t₀ t : ℝ) :
    painleveIVNonlocalConst x t₀ t =
      (1 / 2) * deriv x t ^ 2 - 2 * x t ^ 3 - x t * t + ∫ τ in t₀..t, x τ := rfl

private lemma painleveIV_lam_derivs (p : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ -q.2 * (2 * q.2 ^ 2 + q.1)) p = -p.2 ∧
      partialSnd (fun q : ℝ × ℝ ↦ -q.2 * (2 * q.2 ^ 2 + q.1)) p =
        Real.exp ((0 : ℝ)) * -(6 * p.2 ^ 2 + p.1) := by
  refine ⟨?_, ?_⟩
  · rw [partialFst_def]
    have hd : HasDerivAt (fun t : ℝ ↦ -p.2 * (2 * p.2 ^ 2 + t)) (-p.2) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_add (2 * p.2 ^ 2)).const_mul (-p.2)
    exact hd.deriv
  · rw [partialSnd_def, Real.exp_zero, one_mul]
    have hd : HasDerivAt (fun y : ℝ ↦ -y * (2 * y ^ 2 + p.1)) (-(6 * p.2 ^ 2 + p.1)) p.2 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) p.2 := (hasDerivAt_id p.2).neg
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2 + p.1) (4 * p.2) p.2 := by
        convert (((hasDerivAt_pow 2 p.2).const_mul 2).add_const p.1) using 1
        ring
      convert h1.fun_mul h2 using 1
      ring
    exact hd.deriv

private lemma painleveIVNonlocalConst_eq_ptZero (x : ℝ → ℝ) (t₀ t : ℝ) :
    painleveIVNonlocalConst x t₀ t =
      nonautonomousPtZeroIntegral (fun _ ↦ 0) (fun q ↦ -q.2 * (2 * q.2 ^ 2 + q.1)) x t₀ t := by
  rw [painleveIVNonlocalConst_def, nonautonomousPtZeroIntegral_def, Real.exp_zero, mul_one]
  have hcongr :
      (∫ τ in t₀..t, partialFst (fun q : ℝ × ℝ ↦ -q.2 * (2 * q.2 ^ 2 + q.1)) (τ, x τ)) =
        -(∫ τ in t₀..t, x τ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact (painleveIV_lam_derivs (τ, x τ)).1
  rw [hcongr]
  ring

/-- **Pointwise derivative identity for Painlevé–Gambier IV**: along any `C²` curve `x` on an open
convex interval `J` with `t₀, t ∈ J`, the derivative of `painleveIVNonlocalConst x t₀` at `t`
equals `x'(t) * painleveIVResidual x t`. -/
theorem hasDerivAt_painleveIVNonlocalConst {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (painleveIVNonlocalConst x t₀) (deriv x t * painleveIVResidual x t) t := by
  let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let B : ℝ × ℝ → ℝ := fun q ↦ -(6 * q.2 ^ 2 + q.1)
  let lam : ℝ × ℝ → ℝ := fun q ↦ -q.2 * (2 * q.2 ^ 2 + q.1)
  have hlam : ContDiffOn ℝ 1 lam univ :=
    (contDiff_snd.neg.mul ((contDiff_const.mul (contDiff_snd.pow 2)).add contDiff_fst)).contDiffOn
  have hd := hasDerivAt_nonautonomousPtZeroIntegral isOpen_univ (φ := φ) (B := B) (lam := lam)
    contDiffOn_const hlam (fun p _ ↦ partialFst_const 0 p)
    (fun p _ ↦ (painleveIV_lam_derivs p).2) hJ hJc hx (fun _ _ ↦ mem_univ _) ht₀ ht
  have hfun : nonautonomousPtZeroIntegral φ lam x t₀ = painleveIVNonlocalConst x t₀ := by
    ext s
    exact (painleveIVNonlocalConst_eq_ptZero x t₀ s).symm
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [jacobiResidual_def, painleveIVResidual_def, partialSnd_const, partialFst_const]
  dsimp only [φ, B]
  rw [Real.exp_zero]
  ring

/-- **Conservation of the Painlevé–Gambier IV nonlocal constant**: along any `C²` solution of the
Painlevé–Gambier IV equation on an open convex interval `J`, `painleveIVNonlocalConst x t₀` is
constant on `J`. -/
theorem painleveIVNonlocalConst_eq_const {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hsol : IsPainleveIVSolOn x J)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    painleveIVNonlocalConst x t₀ t₁ = painleveIVNonlocalConst x t₀ t₂ := by
  let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let B : ℝ × ℝ → ℝ := fun q ↦ -(6 * q.2 ^ 2 + q.1)
  let lam : ℝ × ℝ → ℝ := fun q ↦ -q.2 * (2 * q.2 ^ 2 + q.1)
  have hlam : ContDiffOn ℝ 1 lam univ :=
    (contDiff_snd.neg.mul ((contDiff_const.mul (contDiff_snd.pow 2)).add contDiff_fst)).contDiffOn
  have hjac : IsJacobiSolOn φ B x J := by
    refine ⟨hsol.1, fun t ht ↦ ?_⟩
    rw [jacobiResidual_def, partialSnd_const, partialFst_const]
    have hres := hsol.2 t ht
    rw [painleveIVResidual_def] at hres
    dsimp only [B]
    linear_combination hres
  rw [painleveIVNonlocalConst_eq_ptZero, painleveIVNonlocalConst_eq_ptZero]
  exact nonautonomousPtZeroIntegral_eq_const isOpen_univ contDiffOn_const hlam
    (fun p _ ↦ partialFst_const 0 p) (fun p _ ↦ (painleveIV_lam_derivs p).2)
    hJ hJc hjac (fun _ _ ↦ mem_univ _) ht₀ ht₁ ht₂

/-- Pointwise residual `x''(t) - (1 / 2) x(t)⁻¹ x'(t)² - 4 x(t)² - 2 t x(t)` of the
non-autonomous Painlevé–Gambier XX equation. -/
noncomputable def painleveXXResidual (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t - (1 / 2) * (x t)⁻¹ * deriv x t ^ 2 - 4 * x t ^ 2 - 2 * t * x t

/-- Definitional unfolding of `painleveXXResidual`. -/
theorem painleveXXResidual_def (x : ℝ → ℝ) (t : ℝ) :
    painleveXXResidual x t =
      deriv (deriv x) t - (1 / 2) * (x t)⁻¹ * deriv x t ^ 2 - 4 * x t ^ 2 - 2 * t * x t := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a positive `C²` solution of the Painlevé–Gambier XX
equation on `J : Set ℝ`. -/
def IsPainleveXXSolOn (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ (∀ t ∈ J, 0 < x t) ∧ ∀ t ∈ J, painleveXXResidual x t = 0

/-- Characterizes `IsPainleveXXSolOn` in terms of `C²` regularity, positivity, and pointwise
vanishing of `painleveXXResidual`. -/
@[simp, grind =]
theorem isPainleveXXSolOn_iff (x : ℝ → ℝ) (J : Set ℝ) :
    IsPainleveXXSolOn x J ↔
      ContDiffOn ℝ 2 x J ∧ (∀ t ∈ J, 0 < x t) ∧ ∀ t ∈ J, painleveXXResidual x t = 0 :=
  Iff.rfl

/-- Nonlocal constant `(1 / 2) x'(t)² x(t)⁻¹ - 2 x(t) (x(t) + t) + 2 ∫_{t₀}^t x(τ) dτ` associated
to the Painlevé–Gambier XX equation. -/
noncomputable def painleveXXNonlocalConst (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / 2) * deriv x t ^ 2 * (x t)⁻¹ - 2 * x t * (x t + t) + 2 * ∫ τ in t₀..t, x τ

/-- Definitional unfolding of `painleveXXNonlocalConst`. -/
theorem painleveXXNonlocalConst_def (x : ℝ → ℝ) (t₀ t : ℝ) :
    painleveXXNonlocalConst x t₀ t =
      (1 / 2) * deriv x t ^ 2 * (x t)⁻¹ - 2 * x t * (x t + t) + 2 * ∫ τ in t₀..t, x τ := rfl

private lemma painleveXX_data_derivs {p : ℝ × ℝ} (hp : 0 < p.2) :
    partialFst (fun q : ℝ × ℝ ↦ -Real.log q.2) p = 0 ∧
      partialSnd (fun q : ℝ × ℝ ↦ -Real.log q.2) p = -(p.2)⁻¹ ∧
      partialFst (fun q : ℝ × ℝ ↦ -2 * q.2 * (q.2 + q.1)) p = -2 * p.2 ∧
      partialSnd (fun q : ℝ × ℝ ↦ -2 * q.2 * (q.2 + q.1)) p =
        Real.exp (-Real.log p.2) * (-2 * p.2 * (2 * p.2 + p.1)) := by
  have hne : p.2 ≠ 0 := ne_of_gt hp
  refine ⟨by rw [partialFst_def]; exact deriv_const p.1 (-Real.log p.2),
    by rw [partialSnd_def]; exact (Real.hasDerivAt_log hne).fun_neg.deriv, ?_, ?_⟩
  · rw [partialFst_def]
    exact (by simpa using ((hasDerivAt_id p.1).const_add p.2).const_mul (-2 * p.2) :
      HasDerivAt (fun t : ℝ ↦ -2 * p.2 * (p.2 + t)) (-2 * p.2) p.1).deriv
  · rw [partialSnd_def, Real.exp_neg, Real.exp_log hp]
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * y * (y + p.1)) (-2 * (2 * p.2 + p.1)) p.2 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) p.2 := by
        simpa using (hasDerivAt_id p.2).const_mul (-2)
      convert h1.fun_mul ((hasDerivAt_id' p.2).add_const p.1) using 1; ring
    rw [hd.deriv]
    field_simp [hne]

private lemma painleveXXNonlocalConst_eq_ptZero {x : ℝ → ℝ} {t₀ t : ℝ} (ht : 0 < x t) :
    painleveXXNonlocalConst x t₀ t =
      nonautonomousPtZeroIntegral (fun q ↦ -Real.log q.2) (fun q ↦ -2 * q.2 * (q.2 + q.1))
        x t₀ t := by
  rw [painleveXXNonlocalConst_def, nonautonomousPtZeroIntegral_def, Real.exp_neg, Real.exp_log ht]
  have hfun : (fun τ ↦ partialFst (fun q : ℝ × ℝ ↦ -2 * q.2 * (q.2 + q.1)) (τ, x τ)) =
      fun τ ↦ (-2 : ℝ) * x τ := by
    ext τ
    rw [partialFst_def]
    exact (by simpa using ((hasDerivAt_id τ).const_add (x τ)).const_mul (-2 * x τ) :
      HasDerivAt (fun s : ℝ ↦ -2 * x τ * (x τ + s)) (-2 * x τ) τ).deriv
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- **Pointwise derivative identity for Painlevé–Gambier XX**: along any positive `C²` curve `x`
on an open convex interval `J` with `t₀, t ∈ J`, the derivative of `painleveXXNonlocalConst x t₀`
at `t` equals `x'(t) * x(t)⁻¹ * painleveXXResidual x t`. -/
theorem hasDerivAt_painleveXXNonlocalConst {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J) (hpos : ∀ s ∈ J, 0 < x s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (painleveXXNonlocalConst x t₀)
      (deriv x t * (x t)⁻¹ * painleveXXResidual x t) t := by
  let φ : ℝ × ℝ → ℝ := fun q ↦ -Real.log q.2
  let B : ℝ × ℝ → ℝ := fun q ↦ -2 * q.2 * (2 * q.2 + q.1)
  let lam : ℝ × ℝ → ℝ := fun q ↦ -2 * q.2 * (q.2 + q.1)
  have hφ : ContDiffOn ℝ 1 φ (univ ×ˢ Ioi 0) :=
    (contDiffOn_snd.log fun p (hp : p ∈ univ ×ˢ Ioi 0) ↦ ne_of_gt hp.2).neg
  have hlam : ContDiffOn ℝ 1 lam (univ ×ˢ Ioi 0) :=
    ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.add contDiff_fst)).contDiffOn
  have hd := hasDerivAt_nonautonomousPtZeroIntegral (Ω := univ ×ˢ Ioi 0)
    (isOpen_univ.prod isOpen_Ioi) (φ := φ) (B := B) (lam := lam) hφ hlam
    (fun p (hp : p ∈ univ ×ˢ Ioi 0) ↦ (painleveXX_data_derivs hp.2).1)
    (fun p (hp : p ∈ univ ×ˢ Ioi 0) ↦ (painleveXX_data_derivs hp.2).2.2.2)
    hJ hJc hx (fun s hs ↦ ⟨mem_univ s, hpos s hs⟩) ht₀ ht
  have hev : nonautonomousPtZeroIntegral φ lam x t₀ =ᶠ[𝓝 t] painleveXXNonlocalConst x t₀ := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (painleveXXNonlocalConst_eq_ptZero (hpos s hs)).symm
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hdt := painleveXX_data_derivs (p := (t, x t)) (hpos t ht)
  rw [jacobiResidual_def, painleveXXResidual_def, hdt.1, hdt.2.1]
  dsimp only [φ, B]
  rw [Real.exp_neg, Real.exp_log (hpos t ht)]
  ring

/-- **Conservation of the Painlevé–Gambier XX nonlocal constant**: along any positive `C²`
solution of the Painlevé–Gambier XX equation on an open convex interval `J`,
`painleveXXNonlocalConst x t₀` is constant on `J`. -/
theorem painleveXXNonlocalConst_eq_const {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hsol : IsPainleveXXSolOn x J)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    painleveXXNonlocalConst x t₀ t₁ = painleveXXNonlocalConst x t₀ t₂ := by
  let φ : ℝ × ℝ → ℝ := fun q ↦ -Real.log q.2
  let B : ℝ × ℝ → ℝ := fun q ↦ -2 * q.2 * (2 * q.2 + q.1)
  let lam : ℝ × ℝ → ℝ := fun q ↦ -2 * q.2 * (q.2 + q.1)
  have hφ : ContDiffOn ℝ 1 φ (univ ×ˢ Ioi 0) :=
    (contDiffOn_snd.log fun p (hp : p ∈ univ ×ˢ Ioi 0) ↦ ne_of_gt hp.2).neg
  have hlam : ContDiffOn ℝ 1 lam (univ ×ˢ Ioi 0) :=
    ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.add contDiff_fst)).contDiffOn
  have hjac : IsJacobiSolOn φ B x J := by
    refine ⟨hsol.1, fun t ht ↦ ?_⟩
    have hdt := painleveXX_data_derivs (p := (t, x t)) (hsol.2.1 t ht)
    rw [jacobiResidual_def, hdt.1, hdt.2.1]
    have hres := hsol.2.2 t ht
    rw [painleveXXResidual_def] at hres
    dsimp only [B]
    linear_combination hres
  rw [painleveXXNonlocalConst_eq_ptZero (hsol.2.1 t₁ ht₁),
    painleveXXNonlocalConst_eq_ptZero (hsol.2.1 t₂ ht₂)]
  exact nonautonomousPtZeroIntegral_eq_const (Ω := univ ×ˢ Ioi 0)
    (isOpen_univ.prod isOpen_Ioi) hφ hlam
    (fun p (hp : p ∈ univ ×ˢ Ioi 0) ↦ (painleveXX_data_derivs hp.2).1)
    (fun p (hp : p ∈ univ ×ˢ Ioi 0) ↦ (painleveXX_data_derivs hp.2).2.2.2)
    hJ hJc hjac (fun s hs ↦ ⟨mem_univ s, hsol.2.1 s hs⟩) ht₀ ht₁ ht₂

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for `nonautonomousPtZeroIntegral_eq_const` on a genuinely
non-autonomous Jacobi ODE (`∂_t φ = 0`, `∂_t B ≠ 0`): for `φ = 0`, `B(t, x) = -t`,
`λ(t, x) = -t x`, and the solution `x(t) = t³ / 6`, the nonlocal constant evaluates to `0` at
both `t = 0` and `t = 1`. -/
theorem nonautonomousPtZeroIntegral_nonvacuity_witness :
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let B : ℝ × ℝ → ℝ := fun q ↦ -q.1
    let lam : ℝ × ℝ → ℝ := fun q ↦ -q.1 * q.2
    let x : ℝ → ℝ := fun t ↦ t ^ 3 / 6
    IsJacobiSolOn φ B x univ ∧
      (∀ q : ℝ × ℝ, partialFst φ q = 0 ∧ partialSnd lam q = Real.exp (φ q) * B q) ∧
      nonautonomousPtZeroIntegral φ lam x 0 0 = nonautonomousPtZeroIntegral φ lam x 0 1 := by
  intro φ B lam x
  have hcond : ∀ q : ℝ × ℝ, partialFst φ q = 0 ∧ partialSnd lam q = Real.exp (φ q) * B q := by
    intro q
    refine ⟨partialFst_const 0 q, ?_⟩
    rw [partialSnd_def]
    have hd : HasDerivAt (fun y : ℝ ↦ -q.1 * y) (-q.1) q.2 := by
      simpa using (hasDerivAt_id q.2).const_mul (-q.1)
    rw [hd.deriv]; dsimp only [φ, B]; simp
  have hlam_cd : ContDiffOn ℝ 1 lam univ := (contDiff_fst.neg.mul contDiff_snd).contDiffOn
  refine ⟨isJacobiSolOn_cubic, hcond, nonautonomousPtZeroIntegral_eq_const isOpen_univ
    contDiffOn_const hlam_cd (fun q _ ↦ (hcond q).1) (fun q _ ↦ (hcond q).2) isOpen_univ
    convex_univ isJacobiSolOn_cubic (fun _ _ ↦ mem_univ _) (mem_univ 0) (mem_univ 0) (mem_univ 1)⟩

/-- Concrete non-vacuity check for `hasDerivAt_painleveIVNonlocalConst` on the explicit curve
`x(t) = t` at `t = 1`. -/
theorem painleveIV_derivative_witness :
    HasDerivAt (painleveIVNonlocalConst id 0) (-7) 1 := by
  have hd := hasDerivAt_painleveIVNonlocalConst (x := id) (J := univ)
    isOpen_univ convex_univ contDiffOn_id (mem_univ 0) (mem_univ 1)
  refine hd.congr_deriv ?_
  have hd1 : deriv (id : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) := funext fun s ↦ (hasDerivAt_id s).deriv
  rw [painleveIVResidual_def, hd1, deriv_const]
  norm_num

/-- Concrete non-vacuity check for `hasDerivAt_painleveXXNonlocalConst` on the explicit positive
curve `x(t) = exp(t)` at `t = 0`. -/
theorem painleveXX_derivative_witness :
    HasDerivAt (painleveXXNonlocalConst Real.exp 0) (-(7 / 2)) 0 := by
  have hd := hasDerivAt_painleveXXNonlocalConst (x := Real.exp) (J := univ)
    isOpen_univ convex_univ Real.contDiff_exp.contDiffOn (fun s _ ↦ Real.exp_pos s)
    (mem_univ 0) (mem_univ 0)
  refine hd.congr_deriv ?_
  rw [painleveXXResidual_def, Real.deriv_exp, Real.deriv_exp, Real.exp_zero]
  norm_num

end PainleveGambier

end Papers.arxiv_2305_00701
