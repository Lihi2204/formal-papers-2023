module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2302_06343.NavierStokes

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Blown-Up Navier--Stokes Hierarchy and Dynamic Cahn--Hilliard Modulation

Formalization of Section 5.4 (model problem `(M4)` modulation equations: weighted geometric
blow-up with `β = 4`, formal asymptotic hierarchy at orders `ν = 0, 1, 2, 3`, global dynamic
Cahn--Hilliard modulation equation, chart `K₁`/`K₂`/`K₃` specializations, and Remark 5.12 marginal
stability) of Samuel Jelbart and Christian Kuehn, *A Formal Geometric Blow-up Method for Pattern
Forming Systems* (`arXiv:2302.06343v1`), under standard Lean axioms. For Section 3.4 (perturbed
planar Kolmogorov Navier--Stokes flow and conserved static and dynamic long-wave bifurcations), see
`Papers.arxiv_2302_06343.NavierStokes`.

## Main declarations

- `SatisfiesBlownUpNSEqns`, `satisfiesBlownUpNSEqns_of_perturbedKolmogorovNS`,
  `isPerturbedKolmogorovNS_iff_satisfiesBlownUpNSEqns`: blown-up Navier--Stokes system and exact
  two-way chain-rule bridges to the perturbed Kolmogorov Navier--Stokes equations.
- `nsTruncatedField`, `blownUpNSUResidual`, `blownUpNSPResidual`,
  `satisfiesBlownUpNSEqns_iff_residuals`, `satisfiesBlownUpNSEqns_truncated_residual`: truncated
  power-series expansion in `r` and polynomial coefficient extraction of `nsResidualQ1`
  (`ν = 0, 1, 2`) and `nsResidualQ2` (`ν = 0, 1, 2, 3`).
- `BlownUpNSHierarchy`, `IsCahnHilliardModulation`, `blownUpNS_order0`--`blownUpNS_order3_v`,
  `thm_modulation_equations_ns`, `exists_blownUpNSHierarchy_of_cahnHilliard`,
  `exists_nonzero_blownUpNSHierarchy`: complete `ν = 0, 1, 2, 3` derivation of the global dynamic
  Cahn--Hilliard modulation equation and converse smooth existence lift.
- `cahnHilliard_chartK1`, `cahnHilliard_chartK2`, `cahnHilliard_chartK3`, `chartK1Dispersion`,
  `chartK1_linearized_dispersion`, `not_exists_spectralGap_chartK1Dispersion`: chart `K₁, K₂, K₃`
  equations and marginal stability along `{A₁ = 0, ε₁ = 0}`.
- `ns_p0_printed_sin_fails`, `nsPrintedP3RHS`, `ns_p3_printed_eq_ne_exact`: Section 5.4 errata
  witnesses on genuine smooth solutions.

## Source correspondence

- `\eqref{eq:blow-up_iii}`--`\eqref{eq:ns_constraints_blown_up}` and `\eqref{eq:ns_matching_eqns_2}`
  (L2093--2115, L2205--2216): `SatisfiesBlownUpNSEqns`,
  `satisfiesBlownUpNSEqns_of_perturbedKolmogorovNS`,
  `isPerturbedKolmogorovNS_iff_satisfiesBlownUpNSEqns`.
- `\eqref{eq:ns_psi_expansion}`--`\eqref{eq:solvability_ns}` (L2120--2150): `nsTruncatedField`,
  `nsResidualQ1`, `nsResidualQ2`, `satisfiesBlownUpNSEqns_truncated_residual`.
- `\label{thm:modulation_equations_ns}` (L2171--2272) and `\label{rem:hyperbolicity_4}`
  (L2280--2283): `BlownUpNSHierarchy`, `IsCahnHilliardModulation`, `thm_modulation_equations_ns`,
  `exists_blownUpNSHierarchy_of_cahnHilliard`, `cahnHilliard_chartK1`--`cahnHilliard_chartK3`
  (with exit-chart time variable `t₃`, written `t₁` on L2184), `chartK1_linearized_dispersion`,
  `not_exists_spectralGap_chartK1Dispersion`.

## Formalization Notes

- Line 2234 prints `p^(0) = 2√2 sin y ∂_{\bar{x}} A + C₂` instead of
  `2√2 cos y ∂_{\bar{x}} A + C₂` (`ns_p0_printed_sin_fails`).
- `\eqref{eq:p3_eqn}` (L2250--2251) misprints the `v̄ ∂_y v̄` Cauchy product with `∂_{\bar{x}}` and
  weight `3`, and prints `-2 u^(1) ∂_{\bar{x}} v^(1)` instead of `-u^(1) ∂_{\bar{x}} v^(1)`
  (`ns_p3_printed_eq_ne_exact`).
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter Function Real Set Topology
open scoped ContDiff

section BlownUpCahnHilliard

/-- Componentwise blown-up Navier--Stokes system and incompressibility / zero-`y`-mean
constraints with `β = 4`. -/
def SatisfiesBlownUpNSEqns (r dr Rbar epsbar : ℝ → ℝ)
    (ubar vbar pbar : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, Periodic (fun y ↦ ubar x y t) (2 * π) ∧ Periodic (fun y ↦ vbar x y t) (2 * π) ∧
    Periodic (fun y ↦ pbar x y t) (2 * π)) ∧
  (∀ x t, (2 * π)⁻¹ * ∫ y in -π..π, ubar x y t = 0) ∧
  (∀ x y t, partialY vbar x y t = -r t * partialX ubar x y t) ∧
  (∀ x y t, partialY (partialY ubar) x y t =
    √2 * Real.cos y * vbar x y t +
      (√2 * Real.sin y * partialX ubar x y t + vbar x y t * partialY ubar x y t) * r t +
      (ubar x y t * partialX ubar x y t - partialX (partialX ubar) x y t +
        partialX pbar x y t + Rbar t * vbar x y t * Real.cos y) * (r t) ^ 2 +
      Rbar t * Real.sin y * partialX ubar x y t * (r t) ^ 3 +
      (partialT ubar x y t + (r t)⁻¹ * ubar x y t * dr t) * (r t) ^ 4 +
      epsbar t * Real.sin y * (r t) ^ 5) ∧
  ∀ x y t, partialY pbar x y t =
    -partialY (partialX ubar) x y t - √2 * Real.sin y * partialX vbar x y t -
      vbar x y t * partialY vbar x y t +
      (-ubar x y t * partialX vbar x y t + partialX (partialX vbar) x y t) * r t -
      Rbar t * Real.sin y * partialX vbar x y t * (r t) ^ 2 -
      (partialT vbar x y t + vbar x y t * (r t)⁻¹ * dr t) * (r t) ^ 3

private lemma deriv_eq_of_hasDerivAt {f g : ℝ → ℝ} {x d : ℝ} (h : ∀ s, f s = g s)
    (hd : HasDerivAt g d x) : deriv f x = d := by rw [funext h]; exact hd.deriv

private lemma trig_poly_zero_of_integral_zero {g : ℝ → ℝ} {c₀ c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hg : ∫ y in -π..π, g y = 0)
    (heq : ∀ y, g y = c₀ + c₁ * Real.sin y + c₂ * Real.cos y +
      c₃ * (Real.sin y * Real.cos y) + c₄ * (Real.sin y) ^ 2 + c₅ * (Real.cos y) ^ 2) :
    2 * c₀ + c₄ + c₅ = 0 := by
  rw [funext heq, integral_trig_poly_pi] at hg; nlinarith [pi_pos, hg]

private lemma integral_sin_pi : ∫ y in -π..π, Real.sin y = 0 := by
  simpa using integral_trig_poly_pi 0 1 0 0 0 0
private lemma integral_cos_pi : ∫ y in -π..π, Real.cos y = 0 := by
  simpa using integral_trig_poly_pi 0 0 1 0 0 0
private lemma cos_two_mul_eq (y : ℝ) : Real.cos (2 * y) = 1 - 2 * (Real.sin y) ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']; ring
private lemma cos_sq_eq_one_sub_sin_sq (y : ℝ) : (Real.cos y) ^ 2 = 1 - (Real.sin y) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq y]
private lemma sq_sqrt_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma partialX_scale {w : ℝ → ℝ → ℝ → ℝ} (hw : SmoothField3 w) (c r : ℝ → ℝ)
    (x y t : ℝ) :
    partialX (fun x' y' t' ↦ c t' * w (r t' * x') y' t') x y t =
      c t * r t * partialX w (r t * x) y t :=
  ((((hasDerivAt_partialX hw (r t * x) y t).comp x
    (((hasDerivAt_id x).const_mul (r t)).congr_deriv (mul_one _))).const_mul (c t)).congr_deriv
      (by ring)).deriv

private lemma partialY_scale {w : ℝ → ℝ → ℝ → ℝ} (hw : SmoothField3 w) (c r : ℝ → ℝ)
    (x y t : ℝ) :
    partialY (fun x' y' t' ↦ c t' * w (r t' * x') y' t') x y t =
      c t * partialY w (r t * x) y t :=
  ((hasDerivAt_partialY hw (r t * x) y t).const_mul (c t)).deriv

/-- Exact differential-algebraic equivalence between `SatisfiesBlownUpNSEqns` (`β = 4`) and the
perturbed Kolmogorov Navier--Stokes constraints and momentum equations under the blow-up scaling
`u' = r ū(r x, y, t̄)`, `v' = r v̄(r x, y, t̄)`, `p' = r^2 p̄(r x, y, t̄)`, `R' = r^2 R̄`,
`ε = r^6 ε̄`, and slow-frame time desingularization `∂_t ↦ r^4 ∂_{t̄}` for `r(t̄) ≠ 0`. -/
theorem satisfiesBlownUpNSEqns_of_perturbedKolmogorovNS {r dr Rbar epsbar : ℝ → ℝ}
    {ubar vbar pbar : ℝ → ℝ → ℝ → ℝ} (hr : ∀ t, r t ≠ 0) (hdr : ∀ t, HasDerivAt r (dr t) t)
    (hu : SmoothField3 ubar) (hv : SmoothField3 vbar) (hp : SmoothField3 pbar) :
    let u' := fun x y t ↦ r t * ubar (r t * x) y t
    let v' := fun x y t ↦ r t * vbar (r t * x) y t
    let p' := fun x y t ↦ (r t) ^ 2 * pbar (r t * x) y t
    SatisfiesBlownUpNSEqns r dr Rbar epsbar ubar vbar pbar ↔
      SatisfiesNSConstraints u' v' p' ∧
      (∀ x y t, (r t) ^ 4 * deriv (fun s ↦ r s * ubar (r t * x) y s) t =
        -(u' x y t * partialX u' x y t + v' x y t * partialY u' x y t) -
        partialX p' x y t + (partialX (partialX u') x y t + partialY (partialY u') x y t) -
        ((r t) ^ 2 * Rbar t + √2) * (Real.sin y * partialX u' x y t + Real.cos y * v' x y t) -
        (r t) ^ 6 * epsbar t * Real.sin y) ∧
      ∀ x y t, (r t) ^ 4 * deriv (fun s ↦ r s * vbar (r t * x) y s) t =
        -(u' x y t * partialX v' x y t + v' x y t * partialY v' x y t) -
        partialY p' x y t + (partialX (partialX v') x y t + partialY (partialY v') x y t) -
        ((r t) ^ 2 * Rbar t + √2) * (Real.sin y * partialX v' x y t) := by
  intro u' v' p'
  have hux : ∀ x y t, partialX u' x y t = (r t) ^ 2 * partialX ubar (r t * x) y t := fun x y t ↦ by
    dsimp only [u']; rw [partialX_scale hu r r]; ring
  have huxx : ∀ x y t, partialX (partialX u') x y t =
      (r t) ^ 3 * partialX (partialX ubar) (r t * x) y t := fun x y t ↦ by
    rw [partialX_apply, funext fun x' ↦ hux x' y t,
      ← partialX_apply (fun x' y' t' ↦ (r t') ^ 2 * partialX ubar (r t' * x') y' t'),
      partialX_scale (smoothField3_partialX hu) (fun s ↦ (r s) ^ 2) r]; ring
  have hvx : ∀ x y t, partialX v' x y t = (r t) ^ 2 * partialX vbar (r t * x) y t := fun x y t ↦ by
    dsimp only [v']; rw [partialX_scale hv r r]; ring
  have hvxx : ∀ x y t, partialX (partialX v') x y t =
      (r t) ^ 3 * partialX (partialX vbar) (r t * x) y t := fun x y t ↦ by
    rw [partialX_apply, funext fun x' ↦ hvx x' y t,
      ← partialX_apply (fun x' y' t' ↦ (r t') ^ 2 * partialX vbar (r t' * x') y' t'),
      partialX_scale (smoothField3_partialX hv) (fun s ↦ (r s) ^ 2) r]; ring
  have hpx : ∀ x y t, partialX p' x y t = (r t) ^ 3 * partialX pbar (r t * x) y t := fun x y t ↦ by
    dsimp only [p']; rw [partialX_scale hp (fun s ↦ (r s) ^ 2) r]; ring
  have huy := partialY_scale hu r r
  have huyy : ∀ x y t, partialY (partialY u') x y t =
      r t * partialY (partialY ubar) (r t * x) y t := fun x y t ↦ by
    rw [partialY_apply, funext fun y' ↦ huy x y' t,
      ← partialY_apply (fun x' y' t' ↦ r t' * partialY ubar (r t' * x') y' t'),
      partialY_scale (smoothField3_partialY hu) r r]
  have hvy := partialY_scale hv r r
  have hvyy : ∀ x y t, partialY (partialY v') x y t =
      r t * partialY (partialY vbar) (r t * x) y t := fun x y t ↦ by
    rw [partialY_apply, funext fun y' ↦ hvy x y' t,
      ← partialY_apply (fun x' y' t' ↦ r t' * partialY vbar (r t' * x') y' t'),
      partialY_scale (smoothField3_partialY hv) r r]
  have hpy := partialY_scale hp (fun s ↦ (r s) ^ 2) r
  have hut : ∀ xb y t, deriv (fun s ↦ r s * ubar xb y s) t =
      dr t * ubar xb y t + r t * partialT ubar xb y t := fun xb y t ↦
    ((hdr t).fun_mul (hasDerivAt_partialT hu xb y t)).deriv
  have hvt : ∀ xb y t, deriv (fun s ↦ r s * vbar xb y s) t =
      dr t * vbar xb y t + r t * partialT vbar xb y t := fun xb y t ↦
    ((hdr t).fun_mul (hasDerivAt_partialT hv xb y t)).deriv
  have hsurj : ∀ (P : ℝ → ℝ → ℝ → Prop), (∀ xb y t, P xb y t) ↔ ∀ x y t, P (r t * x) y t :=
    fun P ↦ ⟨fun h x y t ↦ h (r t * x) y t, fun h xb y t ↦ by
      simpa [mul_inv_cancel_left₀ (hr t) xb] using h ((r t)⁻¹ * xb) y t⟩
  have hper_iff : (∀ xb t, Periodic (fun y ↦ ubar xb y t) (2 * π) ∧
      Periodic (fun y ↦ vbar xb y t) (2 * π) ∧ Periodic (fun y ↦ pbar xb y t) (2 * π)) ↔
      ∀ x t, Periodic (fun y ↦ u' x y t) (2 * π) ∧ Periodic (fun y ↦ v' x y t) (2 * π) ∧
        Periodic (fun y ↦ p' x y t) (2 * π) := by
    refine ⟨fun h x t ↦ ⟨fun y ↦ congr_arg (r t * ·) ((h (r t * x) t).1 y),
      fun y ↦ congr_arg (r t * ·) ((h (r t * x) t).2.1 y),
      fun y ↦ congr_arg ((r t) ^ 2 * ·) ((h (r t * x) t).2.2 y)⟩, fun h xb t ↦ ?_⟩
    have hx := h ((r t)⁻¹ * xb) t
    have hrx : r t * ((r t)⁻¹ * xb) = xb := mul_inv_cancel_left₀ (hr t) xb
    exact ⟨fun y ↦ mul_left_cancel₀ (hr t) (by simpa [u', hrx] using hx.1 y),
      fun y ↦ mul_left_cancel₀ (hr t) (by simpa [v', hrx] using hx.2.1 y),
      fun y ↦ mul_left_cancel₀ (pow_ne_zero 2 (hr t)) (by simpa [p', hrx] using hx.2.2 y)⟩
  have hmean_iff : (∀ xb t, (2 * π)⁻¹ * ∫ y in -π..π, ubar xb y t = 0) ↔
      ∀ x t, (2 * π)⁻¹ * ∫ y in -π..π, u' x y t = 0 := by
    refine ⟨fun h x t ↦ ?_, fun h xb t ↦ ?_⟩
    · dsimp [u']; rw [intervalIntegral.integral_const_mul, ← mul_left_comm, h (r t * x) t, mul_zero]
    · have hx := h ((r t)⁻¹ * xb) t; dsimp [u'] at hx
      rw [mul_inv_cancel_left₀ (hr t) xb, intervalIntegral.integral_const_mul,
        ← mul_left_comm] at hx
      exact (mul_eq_zero.mp hx).resolve_left (hr t)
  have hinc_iff : (∀ xb y t, partialY vbar xb y t = -r t * partialX ubar xb y t) ↔
      ∀ x y t, partialX u' x y t + partialY v' x y t = 0 := by
    rw [hsurj (fun xb y t ↦ partialY vbar xb y t = -r t * partialX ubar xb y t)]
    exact ⟨fun h x y t ↦ by rw [hux, hvy, h x y t]; ring, fun h x y t ↦
      mul_left_cancel₀ (hr t) (by have h0 := h x y t; rw [hux, hvy] at h0; linarith)⟩
  dsimp only [SatisfiesBlownUpNSEqns]
  rw [satisfiesNSConstraints_iff, hper_iff, hmean_iff, hinc_iff]
  refine ⟨fun ⟨hp1, hm1, hi1, eu, ep⟩ ↦ ⟨⟨hp1, hi1, hm1⟩, fun x y t ↦ ?_, fun x y t ↦ ?_⟩,
    fun ⟨⟨hp1, hi1, hm1⟩, eu, ev⟩ ↦ ⟨hp1, hm1, hi1, ?_, ?_⟩⟩
  · have hr_ne := hr t
    rw [hut, hux, huxx, huy, huyy, hpx]; dsimp only [u', v']
    rw [eu (r t * x) y t]; field_simp [hr_ne]; ring
  · have hi_bar := hinc_iff.mpr hi1; have hr_ne := hr t
    have hvyy_bar : partialY (partialY vbar) (r t * x) y t =
        -r t * partialY (partialX ubar) (r t * x) y t :=
      deriv_eq_of_hasDerivAt (fun y' ↦ hi_bar (r t * x) y' t)
        ((hasDerivAt_partialY (smoothField3_partialX hu) (r t * x) y t).const_mul (-r t))
    rw [hvt, hvx, hvxx, hvy, hvyy, hvyy_bar, hpy]; dsimp only [u', v']
    rw [ep (r t * x) y t]; field_simp [hr_ne]; ring
  · rw [hsurj]; intro x y t
    have hu_at := eu x y t; have hr_ne := hr t
    rw [hut, hux, huxx, huy, huyy, hpx] at hu_at; dsimp only [u', v'] at hu_at
    refine mul_left_cancel₀ hr_ne (sub_eq_zero.mp ?_)
    convert sub_eq_zero.mpr hu_at.symm using 1
    field_simp [hr_ne]; ring
  · have hi_bar := hinc_iff.mpr hi1; rw [hsurj]; intro x y t
    have hvyy_bar : partialY (partialY vbar) (r t * x) y t =
        -r t * partialY (partialX ubar) (r t * x) y t :=
      deriv_eq_of_hasDerivAt (fun y' ↦ hi_bar (r t * x) y' t)
        ((hasDerivAt_partialY (smoothField3_partialX hu) (r t * x) y t).const_mul (-r t))
    have hv_at := ev x y t; have hr_ne := hr t
    rw [hvt, hvx, hvxx, hvy, hvyy, hvyy_bar, hpy] at hv_at; dsimp only [u', v'] at hv_at
    refine mul_left_cancel₀ (pow_ne_zero 2 hr_ne) (sub_eq_zero.mp ?_)
    convert sub_eq_zero.mpr hv_at using 1
    field_simp [hr_ne]; ring

/-- Exact spacetime diffeomorphism bridge for constant `r₀ ≠ 0` (covering both the static
reduction `ε̄ = 0` and rescaling chart `K₂` where `r₂` is constant and `ε̄ = 1`): `(u', v', p', R')`
solves `IsPerturbedKolmogorovNS` if and only if `(ū, v̄, p̄)` is smooth and solves
`SatisfiesBlownUpNSEqns`. -/
theorem isPerturbedKolmogorovNS_iff_satisfiesBlownUpNSEqns {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (εbar : ℝ)
    (ubar vbar pbar : ℝ → ℝ → ℝ → ℝ) (Rbar : ℝ → ℝ) :
    IsPerturbedKolmogorovNS (r₀ ^ 6 * εbar)
      (fun x y t ↦ r₀ * ubar (r₀ * x) y (r₀ ^ 4 * t))
      (fun x y t ↦ r₀ * vbar (r₀ * x) y (r₀ ^ 4 * t))
      (fun x y t ↦ r₀ ^ 2 * pbar (r₀ * x) y (r₀ ^ 4 * t))
      (fun t ↦ r₀ ^ 2 * Rbar (r₀ ^ 4 * t)) ↔
    SmoothField3 ubar ∧ SmoothField3 vbar ∧ SmoothField3 pbar ∧
      (∀ tbar, HasDerivAt Rbar εbar tbar) ∧
      SatisfiesBlownUpNSEqns (fun _ ↦ r₀) (fun _ ↦ 0) Rbar (fun _ ↦ εbar) ubar vbar pbar := by
  have hr4 : r₀ ^ 4 ≠ 0 := pow_ne_zero 4 hr₀
  have hr2 : r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hr₀
  have hsm_iff : ∀ (c : ℝ) (hc : c ≠ 0) (w : ℝ → ℝ → ℝ → ℝ),
      SmoothField3 (fun x y t ↦ c * w (r₀ * x) y (r₀ ^ 4 * t)) ↔ SmoothField3 w := fun c hc w ↦ by
    rw [smoothField3_iff, smoothField3_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ contDiff_const.mul (h.comp
      ((contDiff_const.mul contDiff_fst).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))))⟩
    have hcomp := (contDiff_const (c := c⁻¹)).mul (h.comp
      ((contDiff_const (c := r₀⁻¹).mul contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_const (c := (r₀ ^ 4)⁻¹).mul (contDiff_snd.comp contDiff_snd)))))
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      c⁻¹ * (c * w (r₀ * (r₀⁻¹ * q.1)) q.2.1 (r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * q.2.2)))) at hcomp
    have hfun : (fun q : ℝ × ℝ × ℝ ↦
        c⁻¹ * (c * w (r₀ * (r₀⁻¹ * q.1)) q.2.1 (r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * q.2.2)))) =
        fun q ↦ w q.1 q.2.1 q.2.2 := funext fun q ↦ by
      rw [mul_inv_cancel_left₀ hr₀, mul_inv_cancel_left₀ hr4, inv_mul_cancel_left₀ hc]
    rw [hfun] at hcomp; exact hcomp
  have hR_iff : (∀ t, HasDerivAt (fun s ↦ r₀ ^ 2 * Rbar (r₀ ^ 4 * s)) (r₀ ^ 6 * εbar) t) ↔
      ∀ tbar, HasDerivAt Rbar εbar tbar := by
    refine ⟨fun h tbar ↦ ?_, fun h t ↦ ?_⟩
    · have ht := ((h ((r₀ ^ 4)⁻¹ * tbar)).comp tbar
        (((hasDerivAt_id tbar).const_mul (r₀ ^ 4)⁻¹).congr_deriv (mul_one _))).const_mul (r₀ ^ 2)⁻¹
      change HasDerivAt (fun x ↦ (r₀ ^ 2)⁻¹ * (r₀ ^ 2 * Rbar (r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * x)))) _ tbar
        at ht
      have heq : (fun x ↦ (r₀ ^ 2)⁻¹ * (r₀ ^ 2 * Rbar (r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * x)))) = Rbar :=
        funext fun x ↦ by rw [mul_inv_cancel_left₀ hr4, inv_mul_cancel_left₀ hr2]
      rw [heq] at ht; exact ht.congr_deriv (by field_simp [hr₀])
    · exact (((h (r₀ ^ 4 * t)).comp t
        (((hasDerivAt_id t).const_mul (r₀ ^ 4)).congr_deriv (mul_one _))).const_mul
          (r₀ ^ 2)).congr_deriv (by ring)
  rw [isPerturbedKolmogorovNS_iff, hsm_iff r₀ hr₀ ubar, hsm_iff r₀ hr₀ vbar,
    hsm_iff (r₀ ^ 2) hr2 pbar, hR_iff]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ and_congr_right fun hp ↦ ?_
  let u1 := fun x y tbar ↦ r₀ * ubar (r₀ * x) y tbar
  let v1 := fun x y tbar ↦ r₀ * vbar (r₀ * x) y tbar
  let p1 := fun x y tbar ↦ r₀ ^ 2 * pbar (r₀ * x) y tbar
  let u' := fun x y t ↦ u1 x y (r₀ ^ 4 * t)
  let v' := fun x y t ↦ v1 x y (r₀ ^ 4 * t)
  let p' := fun x y t ↦ p1 x y (r₀ ^ 4 * t)
  have hbr : SatisfiesBlownUpNSEqns (fun _ ↦ r₀) (fun _ ↦ 0) Rbar (fun _ ↦ εbar) ubar vbar pbar ↔
      SatisfiesNSConstraints u1 v1 p1 ∧
      (∀ x y t, r₀ ^ 4 * deriv (fun s ↦ r₀ * ubar (r₀ * x) y s) t =
        -(u1 x y t * partialX u1 x y t + v1 x y t * partialY u1 x y t) -
        partialX p1 x y t + (partialX (partialX u1) x y t + partialY (partialY u1) x y t) -
        (r₀ ^ 2 * Rbar t + √2) * (Real.sin y * partialX u1 x y t + Real.cos y * v1 x y t) -
        r₀ ^ 6 * εbar * Real.sin y) ∧
      ∀ x y t, r₀ ^ 4 * deriv (fun s ↦ r₀ * vbar (r₀ * x) y s) t =
        -(u1 x y t * partialX v1 x y t + v1 x y t * partialY v1 x y t) -
        partialY p1 x y t + (partialX (partialX v1) x y t + partialY (partialY v1) x y t) -
        (r₀ ^ 2 * Rbar t + √2) * (Real.sin y * partialX v1 x y t) :=
    satisfiesBlownUpNSEqns_of_perturbedKolmogorovNS (fun _ ↦ hr₀)
      (fun tbar ↦ hasDerivAt_const tbar r₀) hu hv hp
  rw [hbr]
  have hcon_eq : SatisfiesNSConstraints u' v' p' ↔ SatisfiesNSConstraints u1 v1 p1 := by
    simp only [satisfiesNSConstraints_iff]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun x tb ↦ ?_, fun x y tb ↦ ?_, fun x tb ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun x t ↦ h1 x (r₀ ^ 4 * t),
        fun x y t ↦ h2 x y (r₀ ^ 4 * t), fun x t ↦ h3 x (r₀ ^ 4 * t)⟩⟩
    · set s := r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * tb)
      have hs : s = tb := mul_inv_cancel_left₀ hr4 tb
      have ht : Periodic (fun y ↦ u1 x y s) (2 * π) ∧ Periodic (fun y ↦ v1 x y s) (2 * π) ∧
          Periodic (fun y ↦ p1 x y s) (2 * π) := h1 x ((r₀ ^ 4)⁻¹ * tb)
      rwa [hs] at ht
    · set s := r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * tb)
      have hs : s = tb := mul_inv_cancel_left₀ hr4 tb
      have ht : partialX u1 x y s + partialY v1 x y s = 0 := h2 x y ((r₀ ^ 4)⁻¹ * tb)
      rwa [hs] at ht
    · set s := r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * tb)
      have hs : s = tb := mul_inv_cancel_left₀ hr4 tb
      have ht : (2 * π)⁻¹ * ∫ y in -π..π, u1 x y s = 0 := h3 x ((r₀ ^ 4)⁻¹ * tb)
      rwa [hs] at ht
  have hdt_u : ∀ x y t, partialT u' x y t =
      r₀ ^ 4 * deriv (fun s ↦ r₀ * ubar (r₀ * x) y s) (r₀ ^ 4 * t) := fun x y t ↦ by
    have hd : HasDerivAt (fun s ↦ r₀ * ubar (r₀ * x) y s)
        (r₀ * partialT ubar (r₀ * x) y (r₀ ^ 4 * t)) (r₀ ^ 4 * t) :=
      (hasDerivAt_partialT hu (r₀ * x) y (r₀ ^ 4 * t)).const_mul r₀
    rw [hd.deriv]
    exact (((hd.comp t (((hasDerivAt_id t).const_mul (r₀ ^ 4)).congr_deriv
      (mul_one _))).congr_deriv (by ring)).deriv)
  have hdt_v : ∀ x y t, partialT v' x y t =
      r₀ ^ 4 * deriv (fun s ↦ r₀ * vbar (r₀ * x) y s) (r₀ ^ 4 * t) := fun x y t ↦ by
    have hd : HasDerivAt (fun s ↦ r₀ * vbar (r₀ * x) y s)
        (r₀ * partialT vbar (r₀ * x) y (r₀ ^ 4 * t)) (r₀ ^ 4 * t) :=
      (hasDerivAt_partialT hv (r₀ * x) y (r₀ ^ 4 * t)).const_mul r₀
    rw [hd.deriv]
    exact (((hd.comp t (((hasDerivAt_id t).const_mul (r₀ ^ 4)).congr_deriv
      (mul_one _))).congr_deriv (by ring)).deriv)
  refine ⟨fun ⟨hcon, hR, eu, ev⟩ ↦ ⟨hR, hcon_eq.mp hcon, fun x y tb ↦ ?_, fun x y tb ↦ ?_⟩,
    fun ⟨hR, hcon, eu, ev⟩ ↦ ⟨hcon_eq.mpr hcon, hR, fun x y t ↦ ?_, fun x y t ↦ ?_⟩⟩
  · set s := r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * tb)
    have hs : s = tb := mul_inv_cancel_left₀ hr4 tb
    have h : r₀ ^ 4 * deriv (fun s' ↦ r₀ * ubar (r₀ * x) y s') s =
        -(u1 x y s * partialX u1 x y s + v1 x y s * partialY u1 x y s) -
        partialX p1 x y s + (partialX (partialX u1) x y s + partialY (partialY u1) x y s) -
        (r₀ ^ 2 * Rbar s + √2) * (Real.sin y * partialX u1 x y s + Real.cos y * v1 x y s) -
        r₀ ^ 6 * εbar * Real.sin y := by
      dsimp only [s]; rw [← hdt_u x y ((r₀ ^ 4)⁻¹ * tb)]; exact eu x y ((r₀ ^ 4)⁻¹ * tb)
    rwa [hs] at h
  · set s := r₀ ^ 4 * ((r₀ ^ 4)⁻¹ * tb)
    have hs : s = tb := mul_inv_cancel_left₀ hr4 tb
    have h : r₀ ^ 4 * deriv (fun s' ↦ r₀ * vbar (r₀ * x) y s') s =
        -(u1 x y s * partialX v1 x y s + v1 x y s * partialY v1 x y s) -
        partialY p1 x y s + (partialX (partialX v1) x y s + partialY (partialY v1) x y s) -
        (r₀ ^ 2 * Rbar s + √2) * (Real.sin y * partialX v1 x y s) := by
      dsimp only [s]; rw [← hdt_v x y ((r₀ ^ 4)⁻¹ * tb)]; exact ev x y ((r₀ ^ 4)⁻¹ * tb)
    rwa [hs] at h
  · rw [hdt_u]; exact eu x y (r₀ ^ 4 * t)
  · rw [hdt_v]; exact ev x y (r₀ ^ 4 * t)

/-- Formal residual `Q₁^(ν)` obtained by matching power `r^ν` in the blown-up `ū`-equation. -/
noncomputable def nsResidualQ1 (Rbar : ℝ → ℝ) (u v p : ℕ → ℝ → ℝ → ℝ → ℝ) (ν : ℕ)
    (x y t : ℝ) : ℝ :=
  -partialY (partialY (u ν)) x y t + √2 * Real.cos y * v ν x y t +
    (if 1 ≤ ν then √2 * Real.sin y * partialX (u (ν - 1)) x y t +
      ∑ j ∈ Finset.range ν, v j x y t * partialY (u (ν - 1 - j)) x y t else 0) +
    (if 2 ≤ ν then
      (∑ j ∈ Finset.range (ν - 1), u j x y t * partialX (u (ν - 2 - j)) x y t) -
        partialX (partialX (u (ν - 2))) x y t + partialX (p (ν - 2)) x y t +
        Rbar t * v (ν - 2) x y t * Real.cos y else 0)

/-- Formal residual `Q₂^(ν)` obtained by matching power `r^ν` in the blown-up `p̄`-equation. -/
noncomputable def nsResidualQ2 (r dr Rbar : ℝ → ℝ) (u v p : ℕ → ℝ → ℝ → ℝ → ℝ) (ν : ℕ)
    (x y t : ℝ) : ℝ :=
  -partialY (p ν) x y t - partialY (partialX (u ν)) x y t -
    √2 * Real.sin y * partialX (v ν) x y t -
    (∑ j ∈ Finset.range (ν + 1), v j x y t * partialY (v (ν - j)) x y t) +
    (if 1 ≤ ν then
      -(∑ j ∈ Finset.range ν, u j x y t * partialX (v (ν - 1 - j)) x y t) +
        partialX (partialX (v (ν - 1))) x y t else 0) -
    (if 2 ≤ ν then Rbar t * Real.sin y * partialX (v (ν - 2)) x y t else 0) -
    (if 3 ≤ ν then partialT (v (ν - 3)) x y t + v (ν - 3) x y t * (r t)⁻¹ * dr t else 0)

/-- Order-`3` truncated formal power-series expansion `∑_{k=0}^3 ρ^k w^(k)(x, y, t)`. -/
noncomputable def nsTruncatedField (w : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ x y t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4, ρ ^ k * w k x y t

@[simp] theorem nsTruncatedField_apply (w : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ x y t : ℝ) :
    nsTruncatedField w ρ x y t = ∑ k ∈ Finset.range 4, ρ ^ k * w k x y t := rfl

/-- Residual of the blown-up `ū`-equation at formal expansion parameter `ρ`. -/
noncomputable def blownUpNSUResidual (r dr Rbar epsbar : ℝ → ℝ) (ρ : ℝ)
    (ubar vbar pbar : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -partialY (partialY ubar) x y t + √2 * Real.cos y * vbar x y t +
    (√2 * Real.sin y * partialX ubar x y t + vbar x y t * partialY ubar x y t) * ρ +
    (ubar x y t * partialX ubar x y t - partialX (partialX ubar) x y t +
      partialX pbar x y t + Rbar t * vbar x y t * Real.cos y) * ρ ^ 2 +
    Rbar t * Real.sin y * partialX ubar x y t * ρ ^ 3 +
    (partialT ubar x y t + (r t)⁻¹ * ubar x y t * dr t) * ρ ^ 4 +
    epsbar t * Real.sin y * ρ ^ 5

/-- Residual of the blown-up `p̄`-equation at formal expansion parameter `ρ`. -/
noncomputable def blownUpNSPResidual (r dr Rbar : ℝ → ℝ) (ρ : ℝ)
    (ubar vbar pbar : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -partialY pbar x y t - partialY (partialX ubar) x y t -
    √2 * Real.sin y * partialX vbar x y t - vbar x y t * partialY vbar x y t +
    (-ubar x y t * partialX vbar x y t + partialX (partialX vbar) x y t) * ρ -
    Rbar t * Real.sin y * partialX vbar x y t * ρ ^ 2 -
    (partialT vbar x y t + vbar x y t * (r t)⁻¹ * dr t) * ρ ^ 3

/-- Equivalence between `SatisfiesBlownUpNSEqns` and the vanishing of `blownUpNSUResidual` and
`blownUpNSPResidual` at `ρ = r(t)` alongside the blown-up constraints. -/
theorem satisfiesBlownUpNSEqns_iff_residuals (r dr Rbar epsbar : ℝ → ℝ)
    (ubar vbar pbar : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesBlownUpNSEqns r dr Rbar epsbar ubar vbar pbar ↔
      (∀ x t, Periodic (fun y ↦ ubar x y t) (2 * π) ∧ Periodic (fun y ↦ vbar x y t) (2 * π) ∧
        Periodic (fun y ↦ pbar x y t) (2 * π)) ∧
      (∀ x t, (2 * π)⁻¹ * ∫ y in -π..π, ubar x y t = 0) ∧
      (∀ x y t, partialY vbar x y t = -r t * partialX ubar x y t) ∧
      (∀ x y t, blownUpNSUResidual r dr Rbar epsbar (r t) ubar vbar pbar x y t = 0) ∧
      ∀ x y t, blownUpNSPResidual r dr Rbar (r t) ubar vbar pbar x y t = 0 := by
  dsimp only [SatisfiesBlownUpNSEqns, blownUpNSUResidual, blownUpNSPResidual]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨eu, ep⟩ ↦ ⟨fun x y t ↦ by linarith [eu x y t], fun x y t ↦ by linarith [ep x y t]⟩,
    fun ⟨eu, ep⟩ ↦ ⟨fun x y t ↦ by linarith [eu x y t], fun x y t ↦ by linarith [ep x y t]⟩⟩

private noncomputable def poly4 (a₀ a₁ a₂ a₃ : ℝ) : Polynomial ℝ :=
  Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C a₃ * Polynomial.X ^ 3

private lemma poly4_eval (a₀ a₁ a₂ a₃ ρ : ℝ) :
    (poly4 a₀ a₁ a₂ a₃).eval ρ = a₀ + ρ * a₁ + ρ ^ 2 * a₂ + ρ ^ 3 * a₃ := by
  simp [poly4]; ring

@[simp] private lemma poly4_coeff_zero (a₀ a₁ a₂ a₃ : ℝ) : (poly4 a₀ a₁ a₂ a₃).coeff 0 = a₀ := by
  simp [poly4]
@[simp] private lemma poly4_coeff_one (a₀ a₁ a₂ a₃ : ℝ) : (poly4 a₀ a₁ a₂ a₃).coeff 1 = a₁ := by
  simp [poly4, Polynomial.coeff_X_pow]
@[simp] private lemma poly4_coeff_two (a₀ a₁ a₂ a₃ : ℝ) : (poly4 a₀ a₁ a₂ a₃).coeff 2 = a₂ := by
  simp [poly4, Polynomial.coeff_X_pow]
@[simp] private lemma poly4_coeff_three (a₀ a₁ a₂ a₃ : ℝ) : (poly4 a₀ a₁ a₂ a₃).coeff 3 = a₃ := by
  simp [poly4, Polynomial.coeff_X_pow]

private lemma poly4_mul_eq (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    poly4 a₀ a₁ a₂ a₃ * poly4 b₀ b₁ b₂ b₃ =
      poly4 (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) +
      poly4 (a₁ * b₃ + a₂ * b₂ + a₃ * b₁) (a₂ * b₃ + a₃ * b₂) (a₃ * b₃) 0 * Polynomial.X ^ 4 := by
  simp only [poly4, map_add, map_mul, Polynomial.C_0]; ring

private lemma poly4_mul_coeff_zero (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    (poly4 a₀ a₁ a₂ a₃ * poly4 b₀ b₁ b₂ b₃).coeff 0 = a₀ * b₀ := by
  rw [poly4_mul_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']; simp

@[simp] private lemma poly4_mul_coeff_one (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    (poly4 a₀ a₁ a₂ a₃ * poly4 b₀ b₁ b₂ b₃).coeff 1 = a₀ * b₁ + a₁ * b₀ := by
  rw [poly4_mul_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']; simp

@[simp] private lemma poly4_mul_coeff_two (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    (poly4 a₀ a₁ a₂ a₃ * poly4 b₀ b₁ b₂ b₃).coeff 2 = a₀ * b₂ + a₁ * b₁ + a₂ * b₀ := by
  rw [poly4_mul_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']; simp

@[simp] private lemma poly4_mul_coeff_three (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    (poly4 a₀ a₁ a₂ a₃ * poly4 b₀ b₁ b₂ b₃).coeff 3 =
      a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀ := by
  rw [poly4_mul_eq, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']; simp

private lemma partialX_nsTruncatedField {w : ℕ → ℝ → ℝ → ℝ → ℝ} (hw : ∀ k ≤ 3, SmoothField3 (w k))
    (ρ x y t : ℝ) :
    partialX (nsTruncatedField w ρ) x y t =
      nsTruncatedField (fun k ↦ partialX (w k)) ρ x y t :=
  deriv_eq_of_hasDerivAt (fun s ↦ by simp [nsTruncatedField_apply])
    (HasDerivAt.sum fun k hk ↦ (hasDerivAt_partialX (hw k (by simp at hk; omega)) x y t).const_mul
      (ρ ^ k))

private lemma partialY_nsTruncatedField {w : ℕ → ℝ → ℝ → ℝ → ℝ} (hw : ∀ k ≤ 3, SmoothField3 (w k))
    (ρ x y t : ℝ) :
    partialY (nsTruncatedField w ρ) x y t =
      nsTruncatedField (fun k ↦ partialY (w k)) ρ x y t :=
  deriv_eq_of_hasDerivAt (fun s ↦ by simp [nsTruncatedField_apply])
    (HasDerivAt.sum fun k hk ↦ (hasDerivAt_partialY (hw k (by simp at hk; omega)) x y t).const_mul
      (ρ ^ k))

private lemma partialT_nsTruncatedField {w : ℕ → ℝ → ℝ → ℝ → ℝ} (hw : ∀ k ≤ 3, SmoothField3 (w k))
    (ρ x y t : ℝ) :
    partialT (nsTruncatedField w ρ) x y t =
      nsTruncatedField (fun k ↦ partialT (w k)) ρ x y t :=
  deriv_eq_of_hasDerivAt (fun s ↦ by simp [nsTruncatedField_apply])
    (HasDerivAt.sum fun k hk ↦ (hasDerivAt_partialT (hw k (by simp at hk; omega)) x y t).const_mul
      (ρ ^ k))

/-- Truncated power-series residual bridge: substituting `nsTruncatedField` for `(ū, v̄, p̄)` into
`blownUpNSUResidual` and `blownUpNSPResidual` yields polynomials in `ρ` whose coefficients of
`ρ^0, ρ^1, ρ^2` equal `nsResidualQ1 Rbar u v p ν` (`ν = 0, 1, 2`) and whose coefficients of
`ρ^0, ρ^1, ρ^2, ρ^3` equal `nsResidualQ2 r dr Rbar u v p ν` (`ν = 0, 1, 2, 3`). -/
theorem satisfiesBlownUpNSEqns_truncated_residual (r dr Rbar epsbar : ℝ → ℝ)
    {u v p : ℕ → ℝ → ℝ → ℝ → ℝ} (hu : ∀ k ≤ 3, SmoothField3 (u k))
    (hv : ∀ k ≤ 3, SmoothField3 (v k)) (hp : ∀ k ≤ 3, SmoothField3 (p k)) (x y t : ℝ) :
    ∃ P₁ P₂ : Polynomial ℝ,
      (∀ ρ : ℝ, blownUpNSUResidual r dr Rbar epsbar ρ
        (nsTruncatedField u ρ) (nsTruncatedField v ρ) (nsTruncatedField p ρ) x y t = P₁.eval ρ) ∧
      (∀ ν ≤ 2, P₁.coeff ν = nsResidualQ1 Rbar u v p ν x y t) ∧
      (∀ ρ : ℝ, blownUpNSPResidual r dr Rbar ρ
        (nsTruncatedField u ρ) (nsTruncatedField v ρ) (nsTruncatedField p ρ) x y t = P₂.eval ρ) ∧
      ∀ ν ≤ 3, P₂.coeff ν = nsResidualQ2 r dr Rbar u v p ν x y t := by
  let mkP : (ℕ → ℝ → ℝ → ℝ → ℝ) → Polynomial ℝ := fun w ↦
    poly4 (w 0 x y t) (w 1 x y t) (w 2 x y t) (w 3 x y t)
  have hev : ∀ (w : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ : ℝ), (mkP w).eval ρ = nsTruncatedField w ρ x y t :=
    fun w ρ ↦ by
      simp only [mkP, poly4_eval, nsTruncatedField_apply, Finset.sum_range_succ,
        Finset.sum_range_zero, pow_zero, pow_one, one_mul, zero_add]
  let U := mkP u; let Ux := mkP (fun k ↦ partialX (u k))
  let Uxx := mkP (fun k ↦ partialX (partialX (u k)))
  let Uy := mkP (fun k ↦ partialY (u k)); let Uyy := mkP (fun k ↦ partialY (partialY (u k)))
  let Uxy := mkP (fun k ↦ partialY (partialX (u k))); let Ut := mkP (fun k ↦ partialT (u k))
  let V := mkP v; let Vx := mkP (fun k ↦ partialX (v k))
  let Vxx := mkP (fun k ↦ partialX (partialX (v k)))
  let Vy := mkP (fun k ↦ partialY (v k)); let Vt := mkP (fun k ↦ partialT (v k))
  let Px := mkP (fun k ↦ partialX (p k)); let Py := mkP (fun k ↦ partialY (p k))
  let P₁ : Polynomial ℝ := -Uyy + Polynomial.C (√2 * Real.cos y) * V +
    (Polynomial.C (√2 * Real.sin y) * Ux + V * Uy) * Polynomial.X +
    (U * Ux - Uxx + Px + Polynomial.C (Rbar t * Real.cos y) * V) * Polynomial.X ^ 2 +
    Polynomial.C (Rbar t * Real.sin y) * Ux * Polynomial.X ^ 3 +
    (Ut + Polynomial.C ((r t)⁻¹ * dr t) * U) * Polynomial.X ^ 4 +
    Polynomial.C (epsbar t * Real.sin y) * Polynomial.X ^ 5
  let P₂ : Polynomial ℝ := -Py - Uxy - Polynomial.C (√2 * Real.sin y) * Vx - V * Vy +
    (-(U * Vx) + Vxx) * Polynomial.X -
    Polynomial.C (Rbar t * Real.sin y) * Vx * Polynomial.X ^ 2 -
    (Vt + Polynomial.C ((r t)⁻¹ * dr t) * V) * Polynomial.X ^ 3
  have hux_sm : ∀ k ≤ 3, SmoothField3 (partialX (u k)) := fun k hk ↦ smoothField3_partialX (hu k hk)
  have huy_sm : ∀ k ≤ 3, SmoothField3 (partialY (u k)) := fun k hk ↦ smoothField3_partialY (hu k hk)
  have hvx_sm : ∀ k ≤ 3, SmoothField3 (partialX (v k)) := fun k hk ↦ smoothField3_partialX (hv k hk)
  refine ⟨P₁, P₂, fun ρ ↦ ?_, fun ν hν ↦ ?_, fun ρ ↦ ?_, fun ν hν ↦ ?_⟩
  · have huxx : partialX (partialX (nsTruncatedField u ρ)) x y t =
        nsTruncatedField (fun k ↦ partialX (partialX (u k))) ρ x y t := by
      rw [partialX_apply, show (fun x' ↦ partialX (nsTruncatedField u ρ) x' y t) =
        fun x' ↦ nsTruncatedField (fun k ↦ partialX (u k)) ρ x' y t from
          funext fun x' ↦ partialX_nsTruncatedField hu ρ x' y t,
        ← partialX_apply, partialX_nsTruncatedField hux_sm]
    have huyy : partialY (partialY (nsTruncatedField u ρ)) x y t =
        nsTruncatedField (fun k ↦ partialY (partialY (u k))) ρ x y t := by
      rw [partialY_apply, show (fun y' ↦ partialY (nsTruncatedField u ρ) x y' t) =
        fun y' ↦ nsTruncatedField (fun k ↦ partialY (u k)) ρ x y' t from
          funext fun y' ↦ partialY_nsTruncatedField hu ρ x y' t,
        ← partialY_apply, partialY_nsTruncatedField huy_sm]
    simp only [P₁, U, Ux, Uxx, Uy, Uyy, Ut, V, Px, blownUpNSUResidual, huxx, huyy,
      partialX_nsTruncatedField hu, partialY_nsTruncatedField hu, partialT_nsTruncatedField hu,
      partialX_nsTruncatedField hp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hev]
    ring
  · interval_cases ν <;>
      simp only [P₁, U, Ux, Uxx, Uy, Uyy, Ut, V, Px, mkP, nsResidualQ1, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.sub_self, show 2 - 1 = 1 by omega, Nat.reduceLeDiff, ↓reduceIte,
        Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X_pow',
        poly4_coeff_zero, poly4_coeff_one, poly4_coeff_two, poly4_mul_coeff_zero,
        poly4_mul_coeff_one] <;> ring
  · have huxy : partialY (partialX (nsTruncatedField u ρ)) x y t =
        nsTruncatedField (fun k ↦ partialY (partialX (u k))) ρ x y t := by
      rw [partialY_apply, show (fun y' ↦ partialX (nsTruncatedField u ρ) x y' t) =
        fun y' ↦ nsTruncatedField (fun k ↦ partialX (u k)) ρ x y' t from
          funext fun y' ↦ partialX_nsTruncatedField hu ρ x y' t,
        ← partialY_apply, partialY_nsTruncatedField hux_sm]
    have hvxx : partialX (partialX (nsTruncatedField v ρ)) x y t =
        nsTruncatedField (fun k ↦ partialX (partialX (v k))) ρ x y t := by
      rw [partialX_apply, show (fun x' ↦ partialX (nsTruncatedField v ρ) x' y t) =
        fun x' ↦ nsTruncatedField (fun k ↦ partialX (v k)) ρ x' y t from
          funext fun x' ↦ partialX_nsTruncatedField hv ρ x' y t,
        ← partialX_apply, partialX_nsTruncatedField hvx_sm]
    simp only [P₂, U, Uxy, V, Vx, Vxx, Vy, Vt, Py, blownUpNSPResidual, huxy, hvxx,
      partialX_nsTruncatedField hv, partialY_nsTruncatedField hv, partialT_nsTruncatedField hv,
      partialY_nsTruncatedField hp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hev]
    ring
  · interval_cases ν <;>
      simp only [P₂, U, Uxy, V, Vx, Vxx, Vy, Vt, Py, mkP, nsResidualQ2, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.sub_self, show 2 - 1 = 1 by omega, show 3 - 1 = 2 by omega,
        Nat.reduceLeDiff, ↓reduceIte, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X_pow', poly4_coeff_zero,
        poly4_coeff_one, poly4_coeff_two, poly4_coeff_three, poly4_mul_coeff_zero,
        poly4_mul_coeff_one, poly4_mul_coeff_two, poly4_mul_coeff_three] <;> ring

/-- Smooth `2π`-`y`-periodic zero-`y`-mean formal matching hierarchy at orders `ν = 0, 1, 2`. -/
structure BlownUpNSHierarchy (r dr Rbar : ℝ → ℝ) (u v p : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop where
  u_smooth : ∀ k ≤ 3, SmoothField3 (u k)
  v_smooth : ∀ k ≤ 3, SmoothField3 (v k)
  p_smooth : ∀ k ≤ 3, SmoothField3 (p k)
  periodic_u : ∀ k ≤ 3, ∀ x t, Periodic (fun y ↦ u k x y t) (2 * π)
  periodic_v : ∀ k ≤ 3, ∀ x t, Periodic (fun y ↦ v k x y t) (2 * π)
  periodic_p : ∀ k ≤ 3, ∀ x t, Periodic (fun y ↦ p k x y t) (2 * π)
  u_mean_zero : ∀ ν ≤ 2, ∀ x t, ∫ y in -π..π, u ν x y t = 0
  incomp_zero : ∀ x y t, partialY (v 0) x y t = 0
  incomp_succ : ∀ ν ≤ 2, ∀ x y t, partialX (u ν) x y t + partialY (v (ν + 1)) x y t = 0
  q1_zero : ∀ ν ≤ 2, ∀ x y t, nsResidualQ1 Rbar u v p ν x y t = 0
  q2_zero : ∀ ν ≤ 2, ∀ x y t, nsResidualQ2 r dr Rbar u v p ν x y t = 0

/-- Global dynamic Cahn--Hilliard modulation equation on `(x, t) ∈ ℝ²`. -/
def IsCahnHilliardModulation (r dr Rbar : ℝ → ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  SmoothEnv A ∧ ∀ x t, envT A x t = -(r t)⁻¹ * dr t * A x t -
    3 * iteratedDeriv 4 (fun x' ↦ A x' t) x -
    √2 * Rbar t * iteratedDeriv 2 (fun x' ↦ A x' t) x +
    (2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (A x' t) ^ 3) x

private lemma it2_env (A : ℝ → ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 2 (fun x' ↦ A x' t) x = envX (envX A) x t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; rfl
private lemma it4_env (A : ℝ → ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 4 (fun x' ↦ A x' t) x = envX (envX (envX (envX A))) x t := by
  simp only [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]; rfl
private lemma it2_cube {A : ℝ → ℝ → ℝ} (hA : SmoothEnv A) (x t : ℝ) :
    iteratedDeriv 2 (fun x' ↦ (A x' t) ^ 3) x =
      6 * A x t * (envX A x t) ^ 2 + 3 * (A x t) ^ 2 * envX (envX A) x t := by
  rw [it2_env (fun a b ↦ (A a b) ^ 3)]
  exact deriv_eq_of_hasDerivAt
    (fun x' ↦ (((hasDerivAt_envX hA x' t).fun_pow 3).congr_deriv (by push_cast; ring)).deriv)
    (((((hasDerivAt_envX hA x t).fun_pow 2).const_mul 3).fun_mul
      (hasDerivAt_envX (smoothEnv_envX hA) x t)).congr_deriv (by push_cast; ring))

private lemma blownUpNS_orders012 {r dr Rbar : ℝ → ℝ} {u v p : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : BlownUpNSHierarchy r dr Rbar u v p) :
    let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
    let C₂ := fun x t ↦ p 0 x 0 t - 2 * √2 * envX A x t
    let B₂ := fun x t ↦ v 2 x 0 t + 2 * √2 * A x t * envX A x t
    (∀ x y t, v 0 x y t = A x t) ∧ (∀ x y t, u 0 x y t = -√2 * A x t * Real.cos y) ∧
    (∀ x y t, p 0 x y t = 2 * √2 * envX A x t * Real.cos y + C₂ x t) ∧
    (∀ x y t, v 1 x y t = √2 * envX A x t * Real.sin y + B₁ x t) ∧
    (∀ x y t, u 1 x y t = -√2 * B₁ x t * Real.cos y - √2 * (A x t) ^ 2 * Real.sin y) ∧
    (∀ x y t, v 2 x y t = √2 * envX B₁ x t * Real.sin y -
      2 * √2 * A x t * envX A x t * Real.cos y + B₂ x t) ∧
    (∀ x t, envX C₂ x t = 2 * A x t * envX A x t) ∧
    ∀ x y t, u 2 x y t = -(√2 * B₂ x t - √2 * (A x t) ^ 3 +
      3 * √2 * envX (envX A) x t + Rbar t * A x t) * Real.cos y -
      2 * √2 * A x t * B₁ x t * Real.sin y := by
  let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
  let C₂ := fun x t ↦ p 0 x 0 t - 2 * √2 * envX A x t
  let B₂ := fun x t ↦ v 2 x 0 t + 2 * √2 * A x t * envX A x t
  have hA : SmoothEnv A := smoothEnv_at_zero (h.v_smooth 0 (by omega))
  have hAx := smoothEnv_envX hA
  have hB₁ : SmoothEnv B₁ := smoothEnv_at_zero (h.v_smooth 1 (by omega))
  have hC₂ : SmoothEnv C₂ :=
    (smoothEnv_at_zero (h.p_smooth 0 (by omega))).sub (contDiff_const.mul hAx)
  have hv0 : ∀ x y t, v 0 x y t = A x t := fun x y t ↦ eq_const_of_forall_hasDerivAt_zero
    (fun s ↦ (hasDerivAt_partialY (h.v_smooth 0 (by omega)) x s t).congr_deriv
      (h.incomp_zero x s t)) y
  have hu0 : ∀ x y t, u 0 x y t = -√2 * A x t * Real.cos y := fun x y t ↦ by
    have ⟨_, hs⟩ := solve_periodic_second_order_u (α := √2 * A x t) (β := 0) (γ := 0)
      (contDiff_y_slice (h.u_smooth 0 (by omega)) x t) (h.periodic_u 0 (by omega) x t)
      (h.u_mean_zero 0 (by omega) x t) fun s ↦ by
        have hq := h.q1_zero 0 (by omega) x s t
        simp only [nsResidualQ1, hv0 x s t, Nat.reduceLeDiff, ↓reduceIte, partialY_apply] at hq
        linarith
    linarith [hs y]
  have hux0 : ∀ x y t, partialX (u 0) x y t = -√2 * envX A x t * Real.cos y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hu0 x' y t)
      (((hasDerivAt_envX hA x t).const_mul (-√2)).mul_const _)
  have huxx0 : ∀ x y t, partialX (partialX (u 0)) x y t = -√2 * envX (envX A) x t * Real.cos y :=
    fun x y t ↦ deriv_eq_of_hasDerivAt (fun x' ↦ hux0 x' y t)
      (((hasDerivAt_envX hAx x t).const_mul (-√2)).mul_const _)
  have huy0 : ∀ x y t, partialY (u 0) x y t = √2 * A x t * Real.sin y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun y' ↦ hu0 x y' t)
      (((Real.hasDerivAt_cos y).const_mul _).congr_deriv (by ring))
  have huxy0 : ∀ x y t, partialY (partialX (u 0)) x y t = √2 * envX A x t * Real.sin y :=
    fun x y t ↦ deriv_eq_of_hasDerivAt (fun y' ↦ hux0 x y' t)
      (((Real.hasDerivAt_cos y).const_mul _).congr_deriv (by ring))
  have hvx0 : ∀ x y t, partialX (v 0) x y t = envX A x t := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hv0 x' y t) (hasDerivAt_envX hA x t)
  have hp0 : ∀ x y t, p 0 x y t = 2 * √2 * envX A x t * Real.cos y + C₂ x t := fun x y t ↦ by
    have hp := solve_first_order_v (α := 0) (β := -2 * √2 * envX A x t)
      (contDiff_y_slice (h.p_smooth 0 (by omega)) x t) (fun s ↦ by
        have hq := h.q2_zero 0 (by omega) x s t
        simp only [nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.sub_self, huxy0 x s t, hvx0 x s t, Nat.reduceLeDiff, ↓reduceIte] at hq
        rw [h.incomp_zero x s t, mul_zero, partialY_apply] at hq; linarith) y
    dsimp only [C₂]; linarith
  have hpx0 : ∀ x y t, partialX (p 0) x y t =
      2 * √2 * envX (envX A) x t * Real.cos y + envX C₂ x t := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hp0 x' y t)
      ((((hasDerivAt_envX hAx x t).const_mul (2 * √2)).mul_const _).fun_add
        (hasDerivAt_envX hC₂ x t))
  have hv1 : ∀ x y t, v 1 x y t = √2 * envX A x t * Real.sin y + B₁ x t := fun x y t ↦ by
    have hv := solve_first_order_v (α := √2 * envX A x t) (β := 0)
      (contDiff_y_slice (h.v_smooth 1 (by omega)) x t) (fun s ↦ by
        have hi := h.incomp_succ 0 (by omega) x s t; rw [hux0 x s t, partialY_apply] at hi
        linarith) y
    dsimp only [B₁]; linarith
  have hu1 : ∀ x y t, u 1 x y t = -√2 * B₁ x t * Real.cos y - √2 * (A x t) ^ 2 * Real.sin y :=
    fun x y t ↦ by
      have ⟨_, hs⟩ := solve_periodic_second_order_u (α := √2 * B₁ x t) (β := √2 * (A x t) ^ 2)
        (γ := 0) (contDiff_y_slice (h.u_smooth 1 (by omega)) x t)
        (h.periodic_u 1 (by omega) x t) (h.u_mean_zero 1 (by omega) x t) fun s ↦ by
          have hq := h.q1_zero 1 (by omega) x s t
          simp only [nsResidualQ1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Nat.sub_self, Nat.reduceLeDiff, ↓reduceIte, hv0 x s t, hv1 x s t, hux0 x s t,
            huy0 x s t] at hq
          simp only [partialY_apply] at hq; linarith
      linarith [hs y]
  have hux1 : ∀ x y t, partialX (u 1) x y t =
      -√2 * envX B₁ x t * Real.cos y - 2 * √2 * A x t * envX A x t * Real.sin y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hu1 x' y t)
      (((((hasDerivAt_envX hB₁ x t).const_mul (-√2)).mul_const _).fun_sub
        ((((hasDerivAt_envX hA x t).fun_pow 2).const_mul √2).mul_const _)).congr_deriv
          (by push_cast; ring))
  have huy1 : ∀ x y t, partialY (u 1) x y t =
      -√2 * (A x t) ^ 2 * Real.cos y + √2 * B₁ x t * Real.sin y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun y' ↦ hu1 x y' t) ((((Real.hasDerivAt_cos y).const_mul _).fun_sub
      ((Real.hasDerivAt_sin y).const_mul _)).congr_deriv (by ring))
  have hv2 : ∀ x y t, v 2 x y t = √2 * envX B₁ x t * Real.sin y -
      2 * √2 * A x t * envX A x t * Real.cos y + B₂ x t := fun x y t ↦ by
    have hv := solve_first_order_v (α := √2 * envX B₁ x t) (β := 2 * √2 * A x t * envX A x t)
      (contDiff_y_slice (h.v_smooth 2 (by omega)) x t) (fun s ↦ by
        have hi := h.incomp_succ 1 (by omega) x s t; rw [hux1 x s t, partialY_apply] at hi
        linarith) y
    dsimp only [B₂]; linarith
  have hu2_all : ∀ x t, envX C₂ x t - 2 * A x t * envX A x t = 0 ∧ ∀ y, u 2 x y t =
      -(√2 * B₂ x t - √2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t + Rbar t * A x t) *
        Real.cos y - 2 * √2 * A x t * B₁ x t * Real.sin y := fun x t ↦
    solve_periodic_second_order_u
      (α := √2 * B₂ x t - √2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t + Rbar t * A x t)
      (β := 2 * √2 * A x t * B₁ x t) (γ := envX C₂ x t - 2 * A x t * envX A x t)
      (contDiff_y_slice (h.u_smooth 2 (by omega)) x t) (h.periodic_u 2 (by omega) x t)
      (h.u_mean_zero 2 (by omega) x t) fun s ↦ by
        have hq := h.q1_zero 2 (by omega) x s t
        simp only [nsResidualQ1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.sub_self, show 2 - 1 = 1 by omega, Nat.reduceLeDiff, ↓reduceIte, hv0 x s t,
          hv1 x s t, hv2 x s t, hu0 x s t, hux0 x s t, huxx0 x s t, huy0 x s t, hux1 x s t,
          huy1 x s t, hpx0 x s t] at hq
        simp only [partialY_apply] at hq
        refine eq_of_sub_eq_zero ?_
        have hq0 : -deriv (deriv fun y ↦ u 2 x y t) s + (envX C₂ x t - 2 * A x t * envX A x t +
            (√2 * B₂ x t - √2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t + Rbar t * A x t) *
              Real.cos s + 2 * √2 * A x t * B₁ x t * Real.sin s) = 0 := by
          rw [← hq]; ring_nf; simp only [sq_sqrt_two, cos_sq_eq_one_sub_sin_sq]; ring
        linarith
  exact ⟨hv0, hu0, hp0, hv1, hu1, hv2, fun x t ↦ sub_eq_zero.mp (hu2_all x t).1,
    fun x y t ↦ (hu2_all x t).2 y⟩

/-- Complete `ν = 0` solution of `BlownUpNSHierarchy`: `v^(0) = A`, `u^(0) = -√2 A cos y`,
and `p^(0) = 2√2 (∂_x A) cos y + C₂`. -/
theorem blownUpNS_order0 {r dr Rbar : ℝ → ℝ} {u v p : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : BlownUpNSHierarchy r dr Rbar u v p) :
    let A := fun x t ↦ v 0 x 0 t; let C₂ := fun x t ↦ p 0 x 0 t - 2 * √2 * envX A x t
    (∀ x y t, v 0 x y t = A x t) ∧ (∀ x y t, u 0 x y t = -√2 * A x t * Real.cos y) ∧
    ∀ x y t, p 0 x y t = 2 * √2 * envX A x t * Real.cos y + C₂ x t :=
  let ⟨h0, h1, h2, _⟩ := blownUpNS_orders012 h; ⟨h0, h1, h2⟩

/-- Complete `ν = 1` solution of `BlownUpNSHierarchy`: `v^(1) = √2 (∂_x A) sin y + B₁` and
`u^(1) = -√2 B₁ cos y - √2 A^2 sin y`. -/
theorem blownUpNS_order1 {r dr Rbar : ℝ → ℝ} {u v p : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : BlownUpNSHierarchy r dr Rbar u v p) :
    let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
    (∀ x y t, v 1 x y t = √2 * envX A x t * Real.sin y + B₁ x t) ∧
    ∀ x y t, u 1 x y t = -√2 * B₁ x t * Real.cos y - √2 * (A x t) ^ 2 * Real.sin y :=
  let ⟨_, _, _, h3, h4, _⟩ := blownUpNS_orders012 h; ⟨h3, h4⟩

/-- Complete `ν = 2` solution of `BlownUpNSHierarchy`: determines `v^(2)`, forces
`∂_x C₂ = 2 A ∂_x A`, and uniquely determines `u^(2)`. -/
theorem blownUpNS_order2 {r dr Rbar : ℝ → ℝ} {u v p : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : BlownUpNSHierarchy r dr Rbar u v p) :
    let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
    let C₂ := fun x t ↦ p 0 x 0 t - 2 * √2 * envX A x t
    let B₂ := fun x t ↦ v 2 x 0 t + 2 * √2 * A x t * envX A x t
    (∀ x y t, v 2 x y t = √2 * envX B₁ x t * Real.sin y -
      2 * √2 * A x t * envX A x t * Real.cos y + B₂ x t) ∧
    (∀ x t, envX C₂ x t = 2 * A x t * envX A x t) ∧
    ∀ x y t, u 2 x y t = -(√2 * B₂ x t - √2 * (A x t) ^ 3 +
      3 * √2 * envX (envX A) x t + Rbar t * A x t) * Real.cos y -
      2 * √2 * A x t * B₁ x t * Real.sin y :=
  let ⟨_, _, _, _, _, h5, h6, h7⟩ := blownUpNS_orders012 h; ⟨h5, h6, h7⟩

/-- Vertical velocity profile `v^(3)` at order `ν = 3` from `∂_x u^(2) + ∂_y v^(3) = 0`. -/
theorem blownUpNS_order3_v {r dr Rbar : ℝ → ℝ} {u v p : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : BlownUpNSHierarchy r dr Rbar u v p) (hR_sm : ContDiff ℝ ∞ Rbar) :
    let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
    let B₂ := fun x t ↦ v 2 x 0 t + 2 * √2 * A x t * envX A x t
    let K := fun x t ↦ √2 * B₂ x t - √2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t +
      Rbar t * A x t
    let B₃ := fun x t ↦ v 3 x 0 t + 2 * √2 * envX (fun x' t' ↦ A x' t' * B₁ x' t') x t
    ∀ x y t, v 3 x y t = envX K x t * Real.sin y -
      2 * √2 * envX (fun x' t' ↦ A x' t' * B₁ x' t') x t * Real.cos y + B₃ x t := by
  dsimp only; intro x y t
  obtain ⟨_, _, hu2⟩ := blownUpNS_order2 h
  let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
  let B₂ := fun x t ↦ v 2 x 0 t + 2 * √2 * A x t * envX A x t
  let K := fun x t ↦ √2 * B₂ x t - √2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t + Rbar t * A x t
  have hA : SmoothEnv A := smoothEnv_at_zero (h.v_smooth 0 (by omega))
  have hB₁ : SmoothEnv B₁ := smoothEnv_at_zero (h.v_smooth 1 (by omega))
  have hAB : SmoothEnv (fun x' t' ↦ A x' t' * B₁ x' t') := hA.mul hB₁
  have hB₂ : SmoothEnv B₂ := (smoothEnv_at_zero (h.v_smooth 2 (by omega))).add
    ((contDiff_const.mul hA).mul (smoothEnv_envX hA))
  have hK : SmoothEnv K := ((((contDiff_const.mul hB₂).sub (contDiff_const.mul (hA.pow 3))).add
    (contDiff_const.mul (smoothEnv_envX (smoothEnv_envX hA)))).add ((hR_sm.comp contDiff_snd).mul
      hA))
  have hux2 : ∀ x y t, partialX (u 2) x y t = -envX K x t * Real.cos y -
      2 * √2 * envX (fun x' t' ↦ A x' t' * B₁ x' t') x t * Real.sin y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ by rw [hu2 x' y t]; dsimp only [K, B₂, A, B₁]; ring)
      ((((hasDerivAt_envX hK x t).fun_neg.mul_const (Real.cos y)).fun_sub
        (((hasDerivAt_envX hAB x t).const_mul (2 * √2)).mul_const (Real.sin y))).congr_deriv
          (by ring))
  have hv := solve_first_order_v (α := envX K x t)
    (β := 2 * √2 * envX (fun x' t' ↦ A x' t' * B₁ x' t') x t)
    (contDiff_y_slice (h.v_smooth 3 (by omega)) x t) (fun s ↦ by
      have hi := h.incomp_succ 2 (by omega) x s t
      rw [hux2 x s t, partialY_apply] at hi; linarith) y
  linarith

/-- Solvability of `Q₂^(3) = 0` on smooth `2π`-`y`-periodic zero-`y`-mean solutions of
`BlownUpNSHierarchy` forces `A(x, t) = v^(0)(x, 0, t)` to obey the global dynamic
Cahn--Hilliard modulation equation. -/
theorem thm_modulation_equations_ns {r dr Rbar : ℝ → ℝ} {u v p : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : BlownUpNSHierarchy r dr Rbar u v p) (hR_sm : ContDiff ℝ ∞ Rbar)
    (hsolv : ∀ x y t, nsResidualQ2 r dr Rbar u v p 3 x y t = 0) :
    IsCahnHilliardModulation r dr Rbar (fun x t ↦ v 0 x 0 t) := by
  obtain ⟨hv0, hu0, _, hv1, hu1, hv2, _, _⟩ := blownUpNS_orders012 h
  have hv3 := blownUpNS_order3_v h hR_sm
  let A := fun x t ↦ v 0 x 0 t; let B₁ := fun x t ↦ v 1 x 0 t
  let B₂ := fun x t ↦ v 2 x 0 t + 2 * √2 * A x t * envX A x t
  let K := fun x t ↦ √2 * B₂ x t - √2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t + Rbar t * A x t
  let B₃ := fun x t ↦ v 3 x 0 t + 2 * √2 * envX (fun x' t' ↦ A x' t' * B₁ x' t') x t
  let P := fun x t ↦ A x t * envX A x t
  have hA : SmoothEnv A := smoothEnv_at_zero (h.v_smooth 0 (by omega))
  have hAx := smoothEnv_envX hA; have hAxx := smoothEnv_envX hAx
  have hB₁ : SmoothEnv B₁ := smoothEnv_at_zero (h.v_smooth 1 (by omega))
  have hB₁x := smoothEnv_envX hB₁
  have hAB : SmoothEnv (fun x' t' ↦ A x' t' * B₁ x' t') := hA.mul hB₁
  have hP : SmoothEnv P := hA.mul hAx
  have hB₂ : SmoothEnv B₂ :=
    (smoothEnv_at_zero (h.v_smooth 2 (by omega))).add ((contDiff_const.mul hA).mul hAx)
  have hK : SmoothEnv K := ((((contDiff_const.mul hB₂).sub (contDiff_const.mul (hA.pow 3))).add
    (contDiff_const.mul hAxx)).add ((hR_sm.comp contDiff_snd).mul hA))
  have hB₃ : SmoothEnv B₃ := (smoothEnv_at_zero (h.v_smooth 3 (by omega))).add
    (contDiff_const.mul (smoothEnv_envX hAB))
  refine ⟨hA, fun x t ↦ ?_⟩
  have hvx0 : ∀ y, partialX (v 0) x y t = envX A x t := fun y ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hv0 x' y t) (hasDerivAt_envX hA x t)
  have hvt0 : ∀ y, partialT (v 0) x y t = envT A x t := fun y ↦ by
    simp [partialT_apply, show (fun t' ↦ v 0 x y t') = fun t' ↦ A x t' from
      funext fun t' ↦ hv0 x y t']
  have hvx1 : ∀ y, partialX (v 1) x y t = √2 * envX (envX A) x t * Real.sin y + envX B₁ x t :=
    fun y ↦ deriv_eq_of_hasDerivAt (fun x' ↦ hv1 x' y t)
      ((((hasDerivAt_envX hAx x t).const_mul √2).mul_const (Real.sin y)).fun_add
        (hasDerivAt_envX hB₁ x t))
  have hvx2 : ∀ x' y' t', partialX (v 2) x' y' t' = envX B₂ x' t' -
      2 * √2 * envX P x' t' * Real.cos y' + √2 * envX (envX B₁) x' t' * Real.sin y' :=
    fun x' y' t' ↦ deriv_eq_of_hasDerivAt
      (fun s ↦ by rw [hv2 s y' t']; dsimp only [P, B₂, A, B₁]; ring)
      ((((((hasDerivAt_envX hB₁x x' t').const_mul √2).mul_const (Real.sin y')).fun_sub
        (((hasDerivAt_envX hP x' t').const_mul (2 * √2)).mul_const (Real.cos y'))).fun_add
        (hasDerivAt_envX hB₂ x' t')).congr_deriv (by ring))
  have hvxx2 : ∀ y, partialX (partialX (v 2)) x y t = envX (envX B₂) x t -
      2 * √2 * envX (envX P) x t * Real.cos y + √2 * envX (envX (envX B₁)) x t * Real.sin y :=
    fun y ↦ deriv_eq_of_hasDerivAt (fun x' ↦ hvx2 x' y t)
      ((((hasDerivAt_envX (smoothEnv_envX hB₂) x t).fun_sub
        (((hasDerivAt_envX (smoothEnv_envX hP) x t).const_mul (2 * √2)).mul_const
          (Real.cos y))).fun_add
        (((hasDerivAt_envX (smoothEnv_envX hB₁x) x t).const_mul √2).mul_const (Real.sin y))))
  have hvx3 : ∀ y, partialX (v 3) x y t = envX (envX K) x t * Real.sin y -
      2 * √2 * envX (envX (fun x' t' ↦ A x' t' * B₁ x' t')) x t * Real.cos y + envX B₃ x t :=
    fun y ↦ deriv_eq_of_hasDerivAt (fun x' ↦ hv3 x' y t)
      ((((hasDerivAt_envX (smoothEnv_envX hK) x t).mul_const (Real.sin y)).fun_sub
        (((hasDerivAt_envX (smoothEnv_envX hAB) x t).const_mul (2 * √2)).mul_const
          (Real.cos y))).fun_add (hasDerivAt_envX hB₃ x t))
  let W : ℝ → ℝ := fun y ↦ p 3 x y t + partialX (u 3) x y t +
    (v 0 x y t * v 3 x y t + v 1 x y t * v 2 x y t)
  let W' : ℝ → ℝ := fun y ↦ partialY (p 3) x y t + partialY (partialX (u 3)) x y t +
    (v 0 x y t * partialY (v 3) x y t + v 3 x y t * partialY (v 0) x y t +
      v 1 x y t * partialY (v 2) x y t + v 2 x y t * partialY (v 1) x y t)
  have hW_int : ∫ y in -π..π, (W' y + envX A x t * u 2 x y t) = 0 := by
    have hW_per : Periodic W (2 * π) := fun y ↦ by
      have hu3 : partialX (u 3) x (y + 2 * π) t = partialX (u 3) x y t := by
        simp only [partialX_apply]; congr 1; ext x'; exact h.periodic_u 3 (by omega) x' t y
      have hp3 := h.periodic_p 3 (by omega) x t y
      have hv0p := h.periodic_v 0 (by omega) x t y; have hv1p := h.periodic_v 1 (by omega) x t y
      have hv2p := h.periodic_v 2 (by omega) x t y; have hv3p := h.periodic_v 3 (by omega) x t y
      dsimp only [W]; dsimp only at hp3 hv0p hv1p hv2p hv3p; rw [hp3, hu3, hv0p, hv1p, hv2p, hv3p]
    have hW_d : ∀ y, HasDerivAt W (W' y) y := fun y ↦
      (((hasDerivAt_partialY (h.p_smooth 3 (by omega)) x y t).fun_add
        (hasDerivAt_partialY (smoothField3_partialX (h.u_smooth 3 (by omega))) x y t)).fun_add
        (((hasDerivAt_partialY (h.v_smooth 0 (by omega)) x y t).fun_mul
          (hasDerivAt_partialY (h.v_smooth 3 (by omega)) x y t)).fun_add
          ((hasDerivAt_partialY (h.v_smooth 1 (by omega)) x y t).fun_mul
            (hasDerivAt_partialY (h.v_smooth 2 (by omega)) x y t)))).congr_deriv
        (by dsimp only [W']; ring)
    have hW_c : Continuous W' := by
      have h1 := (contDiff_y_slice (smoothField3_partialY (h.p_smooth 3 (by omega))) x t).continuous
      have h2 := (contDiff_y_slice (smoothField3_partialY
        (smoothField3_partialX (h.u_smooth 3 (by omega)))) x t).continuous
      have h3 := (contDiff_y_slice (h.v_smooth 0 (by omega)) x t).continuous
      have h4 := (contDiff_y_slice (h.v_smooth 1 (by omega)) x t).continuous
      have h5 := (contDiff_y_slice (h.v_smooth 2 (by omega)) x t).continuous
      have h6 := (contDiff_y_slice (h.v_smooth 3 (by omega)) x t).continuous
      have h7 := (contDiff_y_slice (smoothField3_partialY (h.v_smooth 0 (by omega))) x t).continuous
      have h8 := (contDiff_y_slice (smoothField3_partialY (h.v_smooth 1 (by omega))) x t).continuous
      have h9 := (contDiff_y_slice (smoothField3_partialY (h.v_smooth 2 (by omega))) x t).continuous
      have h10 :=
        (contDiff_y_slice (smoothField3_partialY (h.v_smooth 3 (by omega))) x t).continuous
      dsimp only [W']; fun_prop
    rw [intervalIntegral.integral_add (hW_c.intervalIntegrable _ _)
      (((contDiff_y_slice (h.u_smooth 2 (by omega)) x t).continuous.const_mul _).intervalIntegrable
        _ _),
      integral_deriv_eq_zero_of_periodic hW_per hW_d hW_c, intervalIntegral.integral_const_mul,
      h.u_mean_zero 2 (by omega) x t, mul_zero, add_zero]
  have hmean := trig_poly_zero_of_integral_zero
    (c₀ := envX (envX B₂) x t - envT A x t - A x t * (r t)⁻¹ * dr t)
    (c₁ := -√2 * envX B₃ x t + √2 * envX (envX (envX B₁)) x t +
      √2 * (A x t) ^ 2 * envX B₁ x t - Rbar t * envX B₁ x t)
    (c₂ := √2 * A x t * envX B₂ x t - 2 * √2 * envX (envX P) x t + √2 * B₁ x t * envX B₁ x t)
    (c₃ := 4 * envX (envX (fun x' t' ↦ A x' t' * B₁ x' t')) x t +
      2 * A x t * envX (envX B₁) x t + 2 * B₁ x t * envX (envX A) x t)
    (c₄ := -√2 * envX (envX K) x t + 2 * (A x t) ^ 2 * envX (envX A) x t -
      √2 * Rbar t * envX (envX A) x t)
    (c₅ := -4 * A x t * envX P x t) hW_int fun y ↦ by
      have hq := hsolv x y t
      simp only [nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.sub_self, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, Nat.reduceLeDiff,
        ↓reduceIte] at hq
      have hsum : W' y + envX A x t * u 2 x y t = -√2 * Real.sin y * partialX (v 3) x y t -
          (u 0 x y t * partialX (v 2) x y t + u 1 x y t * partialX (v 1) x y t) +
          partialX (partialX (v 2)) x y t - Rbar t * Real.sin y * partialX (v 1) x y t -
          (partialT (v 0) x y t + v 0 x y t * (r t)⁻¹ * dr t) := by
        dsimp only [W']; rw [hvx0 y] at hq; linarith
      rw [hsum, hv0 x y t, hu0 x y t, hu1 x y t, hvt0 y, hvx1 y, hvx2 x y t, hvxx2 y, hvx3 y]
      dsimp only [A, B₁]; ring_nf; simp only [sq_sqrt_two]; ring
  have hP_eq : envX P x t = (envX A x t) ^ 2 + A x t * envX (envX A) x t :=
    (((hasDerivAt_envX hA x t).fun_mul (hasDerivAt_envX hAx x t)).congr_deriv (by ring)).deriv
  have hK1 : ∀ x', envX K x' t = √2 * envX B₂ x' t - 3 * √2 * (A x' t) ^ 2 * envX A x' t +
      3 * √2 * envX (envX (envX A)) x' t + Rbar t * envX A x' t := fun x' ↦
    ((((((hasDerivAt_envX hB₂ x' t).const_mul √2).fun_sub
      (((hasDerivAt_envX hA x' t).fun_pow 3).const_mul √2)).fun_add
      ((hasDerivAt_envX hAxx x' t).const_mul (3 * √2))).fun_add
      ((hasDerivAt_envX hA x' t).const_mul (Rbar t)) |>.congr_deriv (by push_cast; ring)).deriv)
  have hK_xx : envX (envX K) x t = √2 * envX (envX B₂) x t -
      6 * √2 * A x t * (envX A x t) ^ 2 - 3 * √2 * (A x t) ^ 2 * envX (envX A) x t +
      3 * √2 * envX (envX (envX (envX A))) x t + Rbar t * envX (envX A) x t :=
    deriv_eq_of_hasDerivAt hK1 ((((((hasDerivAt_envX (smoothEnv_envX hB₂) x t).const_mul √2).fun_sub
      ((((hasDerivAt_envX hA x t).fun_pow 2).const_mul (3 * √2)).fun_mul
        (hasDerivAt_envX hAx x t))).fun_add
      ((hasDerivAt_envX (smoothEnv_envX hAxx) x t).const_mul (3 * √2))).fun_add
      ((hasDerivAt_envX hAx x t).const_mul (Rbar t))).congr_deriv (by push_cast; ring))
  rw [hK_xx, hP_eq] at hmean; rw [it4_env, it2_env, it2_cube hA]
  have hdiff : (-2 : ℝ) * (envT A x t - (-(r t)⁻¹ * dr t * A x t -
      3 * envX (envX (envX (envX A))) x t - √2 * Rbar t * envX (envX A) x t +
      (2 / 3 : ℝ) * (6 * A x t * (envX A x t) ^ 2 + 3 * (A x t) ^ 2 * envX (envX A) x t))) = 0 :=
    by rw [← hmean]; ring_nf; simp only [sq_sqrt_two]; ring
  linarith

private lemma exists_ch_lift_canonical {r dr Rbar : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (hR_sm : ContDiff ℝ ∞ Rbar) (hCH : IsCahnHilliardModulation r dr Rbar A) :
    ∃ u v p : ℕ → ℝ → ℝ → ℝ → ℝ,
      (∀ x y t, v 0 x y t = A x t ∧ partialX (v 0) x y t = envX A x t ∧
        u 1 x y t = -√2 * (A x t) ^ 2 * Real.sin y ∧
        v 1 x y t = √2 * envX A x t * Real.sin y ∧
        partialX (v 1) x y t = √2 * envX (envX A) x t * Real.sin y ∧
        v 2 x y t = -2 * √2 * (A x t * envX A x t) * Real.cos y ∧
        partialX (v 2) x y t =
          -2 * √2 * ((envX A x t) ^ 2 + A x t * envX (envX A) x t) * Real.cos y ∧
        v 3 x y t = (-3 * √2 * (A x t) ^ 2 * envX A x t +
          3 * √2 * envX (envX (envX A)) x t + Rbar t * envX A x t) * Real.sin y) ∧
      BlownUpNSHierarchy r dr Rbar u v p ∧
      ∀ x y t, nsResidualQ2 r dr Rbar u v p 3 x y t = 0 := by
  obtain ⟨hA, hCH_eq⟩ := hCH
  let P := fun x t ↦ A x t * envX A x t
  let K := fun x t ↦ -√2 * (A x t) ^ 3 + 3 * √2 * envX (envX A) x t + Rbar t * A x t
  let b₁ := fun x t ↦ -A x t * envX K x t + K x t * envX A x t - 2 * √2 * envX (envX P) x t
  let b₂ := fun x t ↦ (3 / 2 : ℝ) * envX (envX (envX (envX A))) x t +
    (√2 / 2 : ℝ) * (Rbar t * envX (envX A) x t) -
    2 * A x t * (envX A x t) ^ 2 - 3 * (A x t) ^ 2 * envX (envX A) x t
  let u : ℕ → ℝ → ℝ → ℝ → ℝ := fun k x y t ↦
    if k = 0 then -√2 * A x t * Real.cos y else if k = 1 then -√2 * (A x t) ^ 2 * Real.sin y
    else if k = 2 then -K x t * Real.cos y else 0
  let v : ℕ → ℝ → ℝ → ℝ → ℝ := fun k x y t ↦
    if k = 0 then A x t else if k = 1 then √2 * envX A x t * Real.sin y
    else if k = 2 then -2 * √2 * P x t * Real.cos y
    else if k = 3 then envX K x t * Real.sin y else 0
  let p : ℕ → ℝ → ℝ → ℝ → ℝ := fun k x y t ↦
    if k = 0 then 2 * √2 * envX A x t * Real.cos y + (A x t) ^ 2
    else if k = 1 then 2 * √2 * P x t * Real.sin y +
      (1 / 2 : ℝ) * envX (envX A) x t * Real.sin (2 * y)
    else if k = 2 then -(2 * √2 * (A x t) ^ 2 * envX A x t -
      2 * √2 * envX (envX (envX A)) x t - 2 * Rbar t * envX A x t) * Real.cos y -
      (1 / 2 : ℝ) * ((envX A x t) ^ 2 + 3 * A x t * envX (envX A) x t) * Real.cos (2 * y)
    else if k = 3 then b₁ x t * Real.sin y + b₂ x t * Real.sin (2 * y) else 0
  have hAx := smoothEnv_envX hA; have hAxx := smoothEnv_envX hAx
  have hAxxx := smoothEnv_envX hAxx; have hAxxxx := smoothEnv_envX hAxxx
  have hP : SmoothEnv P := hA.mul hAx; have hPx := smoothEnv_envX hP
  have hPxx := smoothEnv_envX hPx
  have hK : SmoothEnv K := (((contDiff_const.mul (hA.pow 3)).add (contDiff_const.mul hAxx)).add
    ((hR_sm.comp contDiff_snd).mul hA))
  have hKx := smoothEnv_envX hK
  have hb₁ : SmoothEnv b₁ := ((hA.neg.mul hKx).add (hK.mul hAx)).sub (contDiff_const.mul hPxx)
  have hb₂ : SmoothEnv b₂ := (((contDiff_const.mul hAxxxx).add (contDiff_const.mul
    ((hR_sm.comp contDiff_snd).mul hAxx))).sub ((contDiff_const.mul hA).mul (hAx.pow 2))).sub
    ((contDiff_const.mul (hA.pow 2)).mul hAxx)
  have lift : ∀ {E : ℝ → ℝ → ℝ}, SmoothEnv E →
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ E q.1 q.2.2) := fun hE ↦
    hE.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hPx_eq : ∀ x t, envX P x t = (envX A x t) ^ 2 + A x t * envX (envX A) x t := fun x t ↦
    (((hasDerivAt_envX hA x t).fun_mul (hasDerivAt_envX hAx x t)).congr_deriv (by ring)).deriv
  have hKx_eq : ∀ x t, envX K x t = -3 * √2 * (A x t) ^ 2 * envX A x t +
      3 * √2 * envX (envX (envX A)) x t + Rbar t * envX A x t := fun x t ↦
    (((((hasDerivAt_envX hA x t).fun_pow 3).const_mul (-√2)).fun_add
      ((hasDerivAt_envX hAxx x t).const_mul (3 * √2))).fun_add
      ((hasDerivAt_envX hA x t).const_mul (Rbar t)) |>.congr_deriv (by push_cast; ring)).deriv
  have hKxx_eq : ∀ x t, envX (envX K) x t = -6 * √2 * A x t * (envX A x t) ^ 2 -
      3 * √2 * (A x t) ^ 2 * envX (envX A) x t + 3 * √2 * envX (envX (envX (envX A))) x t +
      Rbar t * envX (envX A) x t := fun x t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hKx_eq x' t)
      (((((((hasDerivAt_envX hA x t).fun_pow 2).const_mul (-3 * √2)).fun_mul
        (hasDerivAt_envX hAx x t)).fun_add ((hasDerivAt_envX hAxxx x t).const_mul (3 * √2))).fun_add
        ((hasDerivAt_envX hAx x t).const_mul (Rbar t))).congr_deriv (by push_cast; ring))
  have hu0x : ∀ x y t, partialX (u 0) x y t = -√2 * envX A x t * Real.cos y := fun x y t ↦
    (((hasDerivAt_envX hA x t).const_mul (-√2)).mul_const _).deriv
  have hu0xx : ∀ x y t, partialX (partialX (u 0)) x y t = -√2 * envX (envX A) x t * Real.cos y :=
    fun x y t ↦ deriv_eq_of_hasDerivAt (fun x' ↦ hu0x x' y t)
      (((hasDerivAt_envX hAx x t).const_mul (-√2)).mul_const _)
  have hu1x : ∀ x y t, partialX (u 1) x y t = -2 * √2 * P x t * Real.sin y := fun x y t ↦
    ((((hasDerivAt_envX hA x t).fun_pow 2).const_mul (-√2)).mul_const _ |>.congr_deriv
      (by dsimp [P]; ring)).deriv
  have hu2x : ∀ x y t, partialX (u 2) x y t = -envX K x t * Real.cos y := fun x y t ↦
    (((hasDerivAt_envX hK x t).neg.mul_const _).congr_deriv (by ring)).deriv
  have hv0x : ∀ x y t, partialX (v 0) x y t = envX A x t := fun _ _ _ ↦ rfl
  have hv0xx : ∀ x y t, partialX (partialX (v 0)) x y t = envX (envX A) x t := fun x y t ↦ by
    rw [partialX_apply, funext fun x' ↦ hv0x x' y t]; rfl
  have hv1x : ∀ x y t, partialX (v 1) x y t = √2 * envX (envX A) x t * Real.sin y := fun x y t ↦
    (((hasDerivAt_envX hAx x t).const_mul √2).mul_const _).deriv
  have hv1xx : ∀ x y t, partialX (partialX (v 1)) x y t =
      √2 * envX (envX (envX A)) x t * Real.sin y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hv1x x' y t)
      (((hasDerivAt_envX hAxx x t).const_mul √2).mul_const _)
  have hv2x : ∀ x y t, partialX (v 2) x y t = -2 * √2 * envX P x t * Real.cos y := fun x y t ↦
    (((hasDerivAt_envX hP x t).const_mul (-2 * √2)).mul_const _).deriv
  have hv2xx : ∀ x y t, partialX (partialX (v 2)) x y t =
      -2 * √2 * envX (envX P) x t * Real.cos y := fun x y t ↦
    deriv_eq_of_hasDerivAt (fun x' ↦ hv2x x' y t)
      (((hasDerivAt_envX hPx x t).const_mul (-2 * √2)).mul_const _)
  have hv3x : ∀ x y t, partialX (v 3) x y t = envX (envX K) x t * Real.sin y := fun x y t ↦
    ((hasDerivAt_envX hKx x t).mul_const _).deriv
  refine ⟨u, v, p, fun x y t ↦ ⟨rfl, hv0x x y t, rfl, rfl, hv1x x y t, rfl,
    by rw [hv2x, hPx_eq], by change envX K x t * Real.sin y = _; rw [hKx_eq]⟩,
    ?_, fun x y t ↦ ?_⟩
  · have hlA := lift hA; have hlAx := lift hAx; have hlAxx := lift hAxx
    have hlAxxx := lift hAxxx; have hlP := lift hP; have hlK := lift hK
    have hlKx := lift hKx; have hlb₁ := lift hb₁; have hlb₂ := lift hb₂
    have hlR : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ Rbar q.2.2) :=
      hR_sm.comp (contDiff_snd.comp contDiff_snd)
    have hcy : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ Real.cos q.2.1) :=
      Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)
    have hsy : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.1) :=
      Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)
    have hc2y : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ Real.cos (2 * q.2.1)) :=
      Real.contDiff_cos.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    have hs2y : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ Real.sin (2 * q.2.1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    refine
      { u_smooth := fun k hk ↦ by
          rw [smoothField3_iff]; interval_cases k <;> simp only [u, ↓reduceIte, Nat.reduceEqDiff]
          · exact (contDiff_const.mul hlA).mul hcy
          · exact (contDiff_const.mul (hlA.pow 2)).mul hsy
          · exact hlK.neg.mul hcy
          · exact contDiff_const
        v_smooth := fun k hk ↦ by
          rw [smoothField3_iff]; interval_cases k <;> simp only [v, ↓reduceIte, Nat.reduceEqDiff]
          · exact hlA
          · exact (contDiff_const.mul hlAx).mul hsy
          · exact (contDiff_const.mul hlP).mul hcy
          · exact hlKx.mul hsy
        p_smooth := fun k hk ↦ by
          rw [smoothField3_iff]; interval_cases k <;> simp only [p, ↓reduceIte, Nat.reduceEqDiff]
          · exact ((contDiff_const.mul hlAx).mul hcy).add (hlA.pow 2)
          · exact ((contDiff_const.mul hlP).mul hsy).add ((contDiff_const.mul hlAxx).mul hs2y)
          · exact (((((contDiff_const.mul (hlA.pow 2)).mul hlAx).sub
              (contDiff_const.mul hlAxxx)).sub ((contDiff_const.mul hlR).mul hlAx)).neg.mul
                hcy).sub ((contDiff_const.mul ((hlAx.pow 2).add
                  ((contDiff_const.mul hlA).mul hlAxx))).mul hc2y)
          · exact (hlb₁.mul hsy).add (hlb₂.mul hs2y)
        periodic_u := fun k hk x t y ↦ by
          interval_cases k <;> simp [u, Real.cos_periodic y, Real.sin_periodic y]
        periodic_v := fun k hk x t y ↦ by
          interval_cases k <;> simp [v, Real.cos_periodic y, Real.sin_periodic y]
        periodic_p := fun k hk x t y ↦ by
          interval_cases k <;> simp [p, Real.cos_periodic y, Real.sin_periodic y,
            periodic_cos_two_mul y, periodic_sin_two_mul y]
        u_mean_zero := fun ν hν x t ↦ by
          interval_cases ν <;> simp [u, intervalIntegral.integral_const_mul, integral_cos_pi,
            integral_sin_pi]
        incomp_zero := fun x y t ↦ by simp [v]
        incomp_succ := fun ν hν x y t ↦ by
          interval_cases ν <;>
            simp only [hu0x, hu1x, hu2x, v, ↓reduceIte, Nat.reduceEqDiff, partialY_apply,
              deriv_const_mul_cos, deriv_const_mul_sin] <;> ring
        q1_zero := fun ν hν x y t ↦ by
          interval_cases ν
          · simp only [nsResidualQ1, u, v, ↓reduceIte, Nat.reduceLeDiff, partialY_apply,
              deriv_const_mul_cos, deriv_const_mul_sin]; ring
          · simp only [nsResidualQ1, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
              Nat.reduceLeDiff, ↓reduceIte, hu0x]
            simp only [u, v, ↓reduceIte, Nat.reduceEqDiff, partialY_apply,
              deriv_const_mul_cos, deriv_const_mul_sin]; ring
          · have hpx0 : partialX (p 0) x y t =
                2 * √2 * envX (envX A) x t * Real.cos y + 2 * A x t * envX A x t :=
              ((((hasDerivAt_envX hAx x t).const_mul (2 * √2)).mul_const _).fun_add
                ((hasDerivAt_envX hA x t).fun_pow 2) |>.congr_deriv (by push_cast; ring)).deriv
            simp only [nsResidualQ1, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
              show 2 - 1 = 1 by omega, Nat.reduceLeDiff, ↓reduceIte, hu0x, hu0xx, hu1x, hpx0]
            simp only [u, v, ↓reduceIte, Nat.reduceEqDiff, partialY_apply, deriv_const_mul_cos,
              deriv_const_mul_sin, P, K]
            ring_nf; simp only [sq_sqrt_two, cos_sq_eq_one_sub_sin_sq]; ring
        q2_zero := fun ν hν x y t ↦ by
          interval_cases ν
          · have huxy0 : partialY (partialX (u 0)) x y t = √2 * envX A x t * Real.sin y := by
              rw [partialY_apply, funext fun y' ↦ hu0x x y' t, deriv_const_mul_cos]; ring
            have hpy0 : partialY (p 0) x y t = -2 * √2 * envX A x t * Real.sin y :=
              ((((Real.hasDerivAt_cos y).const_mul _).fun_add (hasDerivAt_const y _)).congr_deriv
                (by ring)).deriv
            simp only [nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
              Nat.reduceLeDiff, ↓reduceIte, hpy0, huxy0, hv0x]; simp [v]; ring
          · have huxy1 : partialY (partialX (u 1)) x y t = -2 * √2 * P x t * Real.cos y := by
              rw [partialY_apply, funext fun y' ↦ hu1x x y' t, deriv_const_mul_sin]
            have hpy1 : partialY (p 1) x y t =
                2 * √2 * P x t * Real.cos y + envX (envX A) x t * Real.cos (2 * y) :=
              (((Real.hasDerivAt_sin y).const_mul _).fun_add
                (((Real.hasDerivAt_sin (2 * y)).comp y
                  ((hasDerivAt_id y).const_mul 2)).const_mul _)).congr_deriv (by ring) |>.deriv
            simp only [nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
              show 1 - 0 = 1 by omega, Nat.reduceLeDiff, ↓reduceIte, hpy1, huxy1, hv0x, hv0xx,
              hv1x, cos_two_mul_eq]
            simp only [u, v, ↓reduceIte, Nat.reduceEqDiff, partialY_apply, deriv_const,
              deriv_const_mul_sin, P]
            ring_nf; simp only [sq_sqrt_two]; ring
          · have huxy2 : partialY (partialX (u 2)) x y t = envX K x t * Real.sin y := by
              rw [partialY_apply, funext fun y' ↦ hu2x x y' t, deriv_const_mul_cos]; ring
            have hpy2 : partialY (p 2) x y t =
                (2 * √2 * (A x t) ^ 2 * envX A x t - 2 * √2 * envX (envX (envX A)) x t -
                  2 * Rbar t * envX A x t) * Real.sin y +
                ((envX A x t) ^ 2 + 3 * A x t * envX (envX A) x t) * Real.sin (2 * y) :=
              (((Real.hasDerivAt_cos y).const_mul _).fun_sub
                (((Real.hasDerivAt_cos (2 * y)).comp y
                  ((hasDerivAt_id y).const_mul 2)).const_mul _)).congr_deriv (by ring) |>.deriv
            simp only [nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
              show 2 - 0 = 2 by omega, show 2 - 1 = 1 by omega, Nat.reduceLeDiff, ↓reduceIte,
              hpy2, huxy2, hv0x, hv1x, hv1xx, hv2x, hPx_eq x t, hKx_eq x t, Real.sin_two_mul]
            simp only [u, v, ↓reduceIte, Nat.reduceEqDiff, partialY_apply, deriv_const,
              deriv_const_mul_cos, deriv_const_mul_sin, P]
            ring_nf; simp only [sq_sqrt_two]; ring }
  · have huxy3 : partialY (partialX (u 3)) x y t = 0 := by simp [u]
    have hpy3 : partialY (p 3) x y t = b₁ x t * Real.cos y + 2 * b₂ x t * Real.cos (2 * y) :=
      (((Real.hasDerivAt_sin y).const_mul _).fun_add (((Real.hasDerivAt_sin (2 * y)).comp y
        ((hasDerivAt_id y).const_mul 2)).const_mul _)).congr_deriv (by ring) |>.deriv
    have hvt0 : partialT (v 0) x y t = envT A x t := rfl
    have hch := hCH_eq x t; rw [it4_env, it2_env, it2_cube hA] at hch
    simp only [nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      show 3 - 0 = 3 by omega, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, Nat.reduceLeDiff,
      ↓reduceIte, hpy3, huxy3, hv0x, hvt0, hv1x, hv2x, hv2xx, hv3x, cos_two_mul_eq, hKxx_eq x t]
    simp only [u, v, ↓reduceIte, Nat.reduceEqDiff, partialY_apply, deriv_const,
      deriv_const_mul_cos, deriv_const_mul_sin, b₁, b₂]
    rw [hPx_eq x t, hch]; dsimp only [P]
    ring_nf; simp only [sq_sqrt_two, cos_sq_eq_one_sub_sin_sq]; ring

/-- Converse existence theorem: every smooth solution `A` of `IsCahnHilliardModulation` lifts
(via `B₁ = B₂ = B₃ = 0` and `C₂ = A^2`) to explicit smooth `2π`-`y`-periodic zero-`y`-mean fields
`(u, v, p)` satisfying `BlownUpNSHierarchy` and `Q₂^(3) = 0`. -/
theorem exists_blownUpNSHierarchy_of_cahnHilliard {r dr Rbar : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (hR_sm : ContDiff ℝ ∞ Rbar) (hCH : IsCahnHilliardModulation r dr Rbar A) :
    ∃ u v p : ℕ → ℝ → ℝ → ℝ → ℝ,
      (∀ x t, v 0 x 0 t = A x t) ∧
      BlownUpNSHierarchy r dr Rbar u v p ∧
      ∀ x y t, nsResidualQ2 r dr Rbar u v p 3 x y t = 0 := by
  obtain ⟨u, v, p, h0, hH, hQ⟩ := exists_ch_lift_canonical hR_sm hCH
  exact ⟨u, v, p, fun x t ↦ (h0 x 0 t).1, hH, hQ⟩

/-- Non-vacuity check: global smooth non-zero fields `(u, v, p)` satisfying `BlownUpNSHierarchy`
and `Q₂^(3) = 0` with `r(t) = exp t` and `(u 0 0 0 0, v 0 0 0 0) = (-√2, 1)`. -/
theorem exists_nonzero_blownUpNSHierarchy :
    ∃ (r dr Rbar : ℝ → ℝ) (u v p : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ t, 0 < r t ∧ HasDerivAt r (dr t) t) ∧
      u 0 0 0 0 ≠ 0 ∧ v 0 0 0 0 = 1 ∧
      BlownUpNSHierarchy r dr Rbar u v p ∧
      ∀ x y t, nsResidualQ2 r dr Rbar u v p 3 x y t = 0 := by
  let r := Real.exp; let dr := Real.exp; let Rbar : ℝ → ℝ := fun _ ↦ 0
  let A : ℝ → ℝ → ℝ := fun _ t ↦ Real.exp (-t)
  have hCH : IsCahnHilliardModulation r dr Rbar A := by
    refine ⟨Real.contDiff_exp.comp contDiff_snd.neg, fun x t ↦ ?_⟩
    have ht : envT A x t = -Real.exp (-t) :=
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)).deriv
    have h4 : iteratedDeriv 4 (fun _ : ℝ ↦ Real.exp (-t)) x = 0 := by
      rw [it4_env A]; simp [A]
    have h2 : iteratedDeriv 2 (fun _ : ℝ ↦ Real.exp (-t)) x = 0 := by
      rw [it2_env A]; simp [A]
    have h23 : iteratedDeriv 2 (fun _ : ℝ ↦ (Real.exp (-t)) ^ 3) x = 0 := by
      rw [it2_env (fun _ t' ↦ (Real.exp (-t')) ^ 3)]; simp
    rw [ht, h4, h2, h23]; dsimp [r, dr, Rbar, A]
    rw [neg_mul, inv_mul_cancel₀ (Real.exp_pos t).ne']; ring
  obtain ⟨u, v, p, hv0, hH, hQ3⟩ := exists_blownUpNSHierarchy_of_cahnHilliard contDiff_const hCH
  obtain ⟨_, hu0, _⟩ := blownUpNS_order0 hH
  refine ⟨r, dr, Rbar, u, v, p, fun t ↦ ⟨Real.exp_pos t, Real.hasDerivAt_exp t⟩, ?_, ?_, hH, hQ3⟩
  · rw [hu0 0 0 0]; dsimp only; rw [hv0 0 0]
    simp [A, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  · simpa [A] using hv0 0 0

/-- Specialization of `IsCahnHilliardModulation` to entry chart `K₁` (`R̄ = -1`, `β = 4`). -/
theorem cahnHilliard_chartK1 {r₀ ε₀ : ℝ} {A₁ : ℝ → ℝ → ℝ} (hr₀ : 0 < r₀)
    (hCH : IsCahnHilliardModulation (r1Sol 4 r₀ ε₀)
      (fun t₁ ↦ -(1 / 2 : ℝ) * r1Sol 4 r₀ ε₀ t₁ * eps1Sol 4 ε₀ t₁) (fun _ ↦ -1) A₁)
    {x₁ t₁ : ℝ} (hpos : 0 < 2 - (2 + 4 : ℝ) * ε₀ * t₁) :
    envT A₁ x₁ t₁ = eps1Sol 4 ε₀ t₁ / 2 * A₁ x₁ t₁ -
      3 * iteratedDeriv 4 (fun x' ↦ A₁ x' t₁) x₁ +
      √2 * iteratedDeriv 2 (fun x' ↦ A₁ x' t₁) x₁ +
      (2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (A₁ x' t₁) ^ 3) x₁ := by
  have hr_ne : r1Sol 4 r₀ ε₀ t₁ ≠ 0 := (r1Sol_pos 4 hr₀ hpos).ne'
  rw [hCH.2 x₁ t₁]; field_simp [hr_ne]; ring

/-- Specialization of `IsCahnHilliardModulation` to rescaling chart `K₂` (`R₂ = mu2Sol`). -/
theorem cahnHilliard_chartK2 {R₂₀ : ℝ} {r₂ : ℝ → ℝ} {A₂ : ℝ → ℝ → ℝ}
    (hCH : IsCahnHilliardModulation r₂ (fun _ ↦ 0) (mu2Sol R₂₀) A₂) (x₂ t₂ : ℝ) :
    envT A₂ x₂ t₂ = -3 * iteratedDeriv 4 (fun x' ↦ A₂ x' t₂) x₂ -
      √2 * mu2Sol R₂₀ t₂ * iteratedDeriv 2 (fun x' ↦ A₂ x' t₂) x₂ +
      (2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (A₂ x' t₂) ^ 3) x₂ := by
  simpa using hCH.2 x₂ t₂

/-- Specialization of `IsCahnHilliardModulation` to exit chart `K₃` (`R̄ = 1`, `β = 4`), using
`eps3Sol 4 ε₀ t₃`. -/
theorem cahnHilliard_chartK3 {r₀ ε₀ : ℝ} {A₃ : ℝ → ℝ → ℝ} (hr₀ : 0 < r₀)
    (hCH : IsCahnHilliardModulation (r3Sol 4 r₀ ε₀)
      (fun t₃ ↦ (1 / 2 : ℝ) * r3Sol 4 r₀ ε₀ t₃ * eps3Sol 4 ε₀ t₃) (fun _ ↦ 1) A₃)
    {x₃ t₃ : ℝ} (hpos : 0 < 2 + (2 + 4 : ℝ) * ε₀ * t₃) :
    envT A₃ x₃ t₃ = -(eps3Sol 4 ε₀ t₃ / 2) * A₃ x₃ t₃ -
      3 * iteratedDeriv 4 (fun x' ↦ A₃ x' t₃) x₃ -
      √2 * iteratedDeriv 2 (fun x' ↦ A₃ x' t₃) x₃ +
      (2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (A₃ x' t₃) ^ 3) x₃ := by
  have hr_ne : r3Sol 4 r₀ ε₀ t₃ ≠ 0 := (r3Sol_pos 4 hr₀ hpos).ne'
  rw [hCH.2 x₃ t₃]; field_simp [hr_ne]

/-- Linearized spatial dispersion relation `λ_{A₁}(ξ) = -(√2 + 3 ξ^2) ξ^2` in chart `K₁` along
`{A₁ = 0, ε₁ = 0, r₁ ≥ 0}`. -/
noncomputable def chartK1Dispersion (ξ : ℝ) : ℝ := -(√2 + 3 * ξ ^ 2) * ξ ^ 2

@[simp] theorem chartK1Dispersion_apply (ξ : ℝ) :
    chartK1Dispersion ξ = -(√2 + 3 * ξ ^ 2) * ξ ^ 2 := rfl

/-- The chart-`K₁` dispersion curve intersects the origin at `ξ = 0`. -/
theorem chartK1Dispersion_zero : chartK1Dispersion 0 = 0 := by simp

/-- Nonpositivity of `chartK1Dispersion` for all `ξ : ℝ` and strict negativity for `ξ ≠ 0`. -/
theorem chartK1Dispersion_nonpos (ξ : ℝ) :
    chartK1Dispersion ξ ≤ 0 ∧ (ξ ≠ 0 → chartK1Dispersion ξ < 0) := by
  have hpos : 0 < √2 + 3 * ξ ^ 2 :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  rw [chartK1Dispersion_apply]
  exact ⟨by nlinarith [sq_nonneg ξ], fun hξ ↦ by nlinarith [sq_pos_of_ne_zero hξ]⟩

/-- Linearizing the chart-`K₁` Cahn--Hilliard operator around `(A₁ = 0, ε₁ = 0)` yields
`-3 ∂_x^4 + √2 ∂_x^2`, whose action on `x₁ ↦ exp(i ξ x₁)` has eigenvalue `chartK1Dispersion ξ`. -/
theorem chartK1_linearized_dispersion (w : ℝ → ℝ) (ξ x₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (0 : ℝ) / 2 * (s * w x₁) -
        3 * iteratedDeriv 4 (fun x' ↦ s * w x') x₁ +
        √2 * iteratedDeriv 2 (fun x' ↦ s * w x') x₁ +
        (2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (s * w x') ^ 3) x₁)
      (-3 * iteratedDeriv 4 w x₁ + √2 * iteratedDeriv 2 w x₁) 0 ∧
    (-3 * iteratedDeriv 4 (fun x' : ℝ ↦ Complex.exp (Complex.I * ξ * x')) x₁ +
        (√2 : ℂ) * iteratedDeriv 2 (fun x' : ℝ ↦ Complex.exp (Complex.I * ξ * x')) x₁) =
      (chartK1Dispersion ξ : ℂ) * Complex.exp (Complex.I * ξ * x₁) := by
  have hit_smul : ∀ (n : ℕ) (c : ℝ) (g : ℝ → ℝ),
      iteratedDeriv n (fun x' ↦ c * g x') x₁ = c * iteratedDeriv n g x₁ := by
    intro n c g; induction n generalizing g with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ',
        show deriv (fun x' ↦ c * g x') = fun x' ↦ c * deriv g x' from
          funext fun x' ↦ deriv_const_mul_field c, ih]
  refine ⟨?_, ?_⟩
  · have hlin : (fun s : ℝ ↦ (0 : ℝ) / 2 * (s * w x₁) -
        3 * iteratedDeriv 4 (fun x' ↦ s * w x') x₁ +
        √2 * iteratedDeriv 2 (fun x' ↦ s * w x') x₁ +
        (2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (s * w x') ^ 3) x₁) =
      fun s ↦ s * (-3 * iteratedDeriv 4 w x₁ + √2 * iteratedDeriv 2 w x₁) +
        s ^ 3 * ((2 / 3 : ℝ) * iteratedDeriv 2 (fun x' ↦ (w x') ^ 3) x₁) := funext fun s ↦ by
      have hc : (fun x' ↦ (s * w x') ^ 3) = fun x' ↦ s ^ 3 * (w x') ^ 3 := funext fun _ ↦ by ring
      rw [hit_smul 4 s w, hit_smul 2 s w, hc, hit_smul 2 (s ^ 3) (fun x' ↦ (w x') ^ 3)]; ring
    rw [hlin]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_pow 3).mul_const _)).congr_deriv
      (by simp only [id]; push_cast; ring)
  · let e : ℝ → ℂ := fun x' ↦ Complex.exp (Complex.I * ξ * x')
    have hd1 : ∀ c : ℂ, deriv (fun x' : ℝ ↦ c * e x') = fun x' ↦ (c * (Complex.I * ξ)) * e x' :=
      fun c ↦ funext fun x' ↦ by
        have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (ξ : ℂ) * (t : ℂ)) (Complex.I * ξ) x' :=
          by simpa [mul_one] using
            (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x')).const_mul (Complex.I * (ξ : ℂ))
        have he : HasDerivAt e ((Complex.I * ξ) * e x') x' :=
          ((Complex.hasDerivAt_exp (Complex.I * ξ * x')).comp x' harg).congr_deriv (by ring)
        exact ((he.const_mul c).congr_deriv (by ring)).deriv
    have hI2 : Complex.I * (ξ : ℂ) * (Complex.I * ξ) = -(ξ : ℂ) ^ 2 := by
      rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
    have hi2 : iteratedDeriv 2 e x₁ = (-(ξ : ℂ) ^ 2) * e x₁ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        show e = fun x' ↦ (1 : ℂ) * e x' from funext fun _ ↦ (one_mul _).symm, hd1, hd1]
      simp only [one_mul, ← mul_assoc, hI2]
    have hi4 : iteratedDeriv 4 e x₁ = ((ξ : ℂ) ^ 4) * e x₁ := by
      simp only [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
        show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
      rw [show deriv e = fun x' ↦ (1 * (Complex.I * ξ)) * e x' from by
        simpa [one_mul] using hd1 1, hd1, hd1, hd1]
      have hI4 : (1 : ℂ) * (Complex.I * ξ) * (Complex.I * ξ) * (Complex.I * ξ) * (Complex.I * ξ) =
          (ξ : ℂ) ^ 4 := by
        calc _ = (Complex.I ^ 2) ^ 2 * (ξ : ℂ) ^ 4 := by ring
          _ = (ξ : ℂ) ^ 4 := by rw [Complex.I_sq]; ring
      rw [hI4]
    change -3 * iteratedDeriv 4 e x₁ + (√2 : ℂ) * iteratedDeriv 2 e x₁ =
      (chartK1Dispersion ξ : ℂ) * e x₁
    rw [hi4, hi2, chartK1Dispersion_apply]; push_cast; ring

/-- Marginal stability in chart `K₁`: `chartK1Dispersion` has no uniform negative spectral gap. -/
theorem not_exists_spectralGap_chartK1Dispersion :
    ¬ ∃ γ > 0, ∀ ξ : ℝ, chartK1Dispersion ξ ≤ -γ := by
  rintro ⟨γ, hγ, hall⟩; linarith [hall 0, chartK1Dispersion_zero]

/-- Leading-order pressure erratum witness: with `u^(0) = -√2 cos y A` and `v^(0) = A`, the
repaired profile `p^(0) = 2√2 cos y ∂_x A + C₂` satisfies the `ν = 0` pressure equation
`∂_y p^(0) = -∂_{x y}^2 u^(0) - √2 sin y ∂_x v^(0) = -2√2 sin y ∂_x A` identically, whereas the
printed `2√2 sin y ∂_x A + C₂` has `∂_y = 2√2 cos y ∂_x A` and fails at `y = 0` whenever
`∂_x A ≠ 0` (e.g. for `A(x, t) = sin x` at `(0, 0)`). -/
theorem ns_p0_printed_sin_fails {A C₂ : ℝ → ℝ → ℝ} (hA : SmoothEnv A) :
    let v0 : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ A x t
    let u0 : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ -√2 * A x t * Real.cos y
    let p0_printed : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ 2 * √2 * Real.sin y * envX A x t + C₂ x t
    let p0_repaired : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ 2 * √2 * Real.cos y * envX A x t + C₂ x t
    (∀ x y t, partialY p0_repaired x y t =
      -partialY (partialX u0) x y t - √2 * Real.sin y * partialX v0 x y t) ∧
    (∀ x t, envX A x t ≠ 0 →
      partialY p0_printed x 0 t ≠
        -partialY (partialX u0) x 0 t - √2 * Real.sin 0 * partialX v0 x 0 t) ∧
    (SmoothEnv (fun x _ ↦ Real.sin x) ∧ envX (fun x _ ↦ Real.sin x) 0 0 ≠ 0) := by
  intro v0 u0 p0_printed p0_repaired
  have hux0 : ∀ x y t, partialX u0 x y t = -√2 * envX A x t * Real.cos y := fun x y t ↦
    (((hasDerivAt_envX hA x t).const_mul (-√2)).mul_const (Real.cos y)).deriv
  have huxy0 : ∀ x y t, partialY (partialX u0) x y t = √2 * envX A x t * Real.sin y :=
    fun x y t ↦ deriv_eq_of_hasDerivAt (fun y' ↦ hux0 x y' t)
      (((Real.hasDerivAt_cos y).const_mul (-√2 * envX A x t)).congr_deriv (by ring))
  have hvx0 : ∀ x y t, partialX v0 x y t = envX A x t := fun _ _ _ ↦ rfl
  have hpy_rep : ∀ x y t, partialY p0_repaired x y t = -2 * √2 * Real.sin y * envX A x t :=
    fun x y t ↦ ((((Real.hasDerivAt_cos y).const_mul (2 * √2)).mul_const (envX A x t)).fun_add
      (hasDerivAt_const y (C₂ x t)) |>.congr_deriv (by ring)).deriv
  have hpy_prt : ∀ x y t, partialY p0_printed x y t = 2 * √2 * Real.cos y * envX A x t :=
    fun x y t ↦ ((((Real.hasDerivAt_sin y).const_mul (2 * √2)).mul_const (envX A x t)).fun_add
      (hasDerivAt_const y (C₂ x t)) |>.congr_deriv (by ring)).deriv
  refine ⟨fun x y t ↦ by rw [hpy_rep, huxy0, hvx0]; ring, fun x t hne heq ↦ ?_,
    Real.contDiff_sin.comp contDiff_fst, ?_⟩
  · rw [hpy_prt, huxy0, hvx0, Real.cos_zero, Real.sin_zero] at heq
    have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact hne ((mul_eq_zero.mp (by linarith : (2 * √2 : ℝ) * envX A x t = 0)).resolve_left
      (mul_ne_zero two_ne_zero hs2))
  · rw [envX_apply, Real.deriv_sin, Real.cos_zero]; exact one_ne_zero

/-- Right-hand side of the printed order-`3` pressure equation, containing the misprinted
`∂_{\bar{x}}` derivatives and weights `3, 2` on the `v̄ ∂_y v̄` and `ū ∂_{\bar{x}} v̄` products. -/
noncomputable def nsPrintedP3RHS (r dr Rbar : ℝ → ℝ) (u v : ℕ → ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  -partialY (partialX (u 3)) x y t - √2 * Real.sin y * partialX (v 3) x y t -
    v 0 x y t * partialX (v 2) x y t - 3 * v 2 x y t * partialX (v 1) x y t -
    v 3 x y t * partialX (v 0) x y t - u 0 x y t * partialX (v 2) x y t -
    2 * u 1 x y t * partialX (v 1) x y t - u 2 x y t * partialX (v 0) x y t +
    partialX (partialX (v 2)) x y t - Rbar t * Real.sin y * partialX (v 1) x y t -
    (partialT (v 0) x y t + v 0 x y t * (r t)⁻¹ * dr t)

/-- Order-`3` pressure equation erratum witness: records the exact algebraic difference between
`nsPrintedP3RHS` and `nsResidualQ2 ... 3`, and constructs a genuine global smooth `2π`-periodic
zero-`y`-mean solution `(u, v, p)` satisfying `BlownUpNSHierarchy` and `Q₂^(3) = 0` everywhere on
`ℝ³` (lifted from the stationary Cahn--Hilliard kink `A(x, t) = 3 tanh x` at `R̄ = 3√2`) on which
`∂_y p^(3) ≠ nsPrintedP3RHS` at `(0, π / 2, 0)`. -/
theorem ns_p3_printed_eq_ne_exact :
    (∀ (r dr Rbar : ℝ → ℝ) (u v p : ℕ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ),
      (-partialY (p 3) x y t + nsPrintedP3RHS r dr Rbar u v x y t) -
          nsResidualQ2 r dr Rbar u v p 3 x y t =
        (-v 0 x y t * partialX (v 2) x y t - 3 * v 2 x y t * partialX (v 1) x y t -
          v 3 x y t * partialX (v 0) x y t - u 1 x y t * partialX (v 1) x y t) +
        (v 0 x y t * partialY (v 3) x y t + v 1 x y t * partialY (v 2) x y t +
          v 2 x y t * partialY (v 1) x y t + v 3 x y t * partialY (v 0) x y t)) ∧
    ∃ (r dr Rbar : ℝ → ℝ) (u v p : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ t, 0 < r t ∧ HasDerivAt r (dr t) t) ∧ ContDiff ℝ ∞ Rbar ∧
      BlownUpNSHierarchy r dr Rbar u v p ∧
      (∀ x y t, nsResidualQ2 r dr Rbar u v p 3 x y t = 0) ∧
      partialY (p 3) 0 (π / 2) 0 ≠ nsPrintedP3RHS r dr Rbar u v 0 (π / 2) 0 := by
  refine ⟨fun r dr Rbar u v p x y t ↦ ?_, ?_⟩
  · simp only [nsPrintedP3RHS, nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_self, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, Nat.reduceLeDiff, ↓reduceIte]
    ring
  · let r : ℝ → ℝ := fun _ ↦ 1; let dr : ℝ → ℝ := fun _ ↦ 0
    let Rbar : ℝ → ℝ := fun _ ↦ 3 * √2; let A : ℝ → ℝ → ℝ := fun x _ ↦ 3 * Real.tanh x
    have hdt : ∀ x, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := fun x ↦
      (Real.hasDerivAt_tanh x).congr_deriv (Real.one_sub_tanh_sq x).symm
    have hA_sm : SmoothEnv A :=
      (contDiff_const (c := (3 : ℝ))).mul (Real.contDiff_tanh.comp contDiff_fst)
    have hAx : ∀ x t, envX A x t = 3 * (1 - Real.tanh x ^ 2) := fun x _ ↦
      ((hdt x).const_mul 3).deriv
    have hAxx : ∀ x t, envX (envX A) x t = -6 * Real.tanh x + 6 * Real.tanh x ^ 3 := fun x t ↦
      deriv_eq_of_hasDerivAt (fun x' ↦ hAx x' t)
        ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hdt x).fun_pow 2)).const_mul 3).congr_deriv
          (by push_cast; ring))
    have hAxxx : ∀ x t, envX (envX (envX A)) x t =
        -6 + 24 * Real.tanh x ^ 2 - 18 * Real.tanh x ^ 4 := fun x t ↦
      deriv_eq_of_hasDerivAt (fun x' ↦ hAxx x' t)
        ((((hdt x).const_mul (-6)).fun_add (((hdt x).fun_pow 3).const_mul 6)).congr_deriv
          (by push_cast; ring))
    have hAxxxx : ∀ x t, envX (envX (envX (envX A))) x t =
        (48 * Real.tanh x - 72 * Real.tanh x ^ 3) * (1 - Real.tanh x ^ 2) := fun x t ↦
      deriv_eq_of_hasDerivAt (fun x' ↦ hAxxx x' t)
        (((((hasDerivAt_const x (-6 : ℝ)).fun_add (((hdt x).fun_pow 2).const_mul 24)).fun_sub
          (((hdt x).fun_pow 4).const_mul 18))).congr_deriv (by push_cast; ring))
    have hCH : IsCahnHilliardModulation r dr Rbar A := by
      refine ⟨hA_sm, fun x t ↦ ?_⟩
      have ht : envT A x t = 0 := by simp [A]
      rw [ht, it4_env, it2_env, it2_cube hA_sm, hAxxxx, hAxx, hAx]
      dsimp only [r, dr, Rbar, A]; ring_nf; simp only [sq_sqrt_two]; ring
    obtain ⟨u, v, p, h0, hH, hQ3⟩ := exists_ch_lift_canonical contDiff_const hCH
    refine ⟨r, dr, Rbar, u, v, p, fun t ↦ ⟨by norm_num, hasDerivAt_const t 1⟩, contDiff_const,
      hH, hQ3, fun heq ↦ ?_⟩
    obtain ⟨hv0, hvx0, hu1, hv1, hvx1, hv2, hvx2, hv3⟩ := h0 0 (π / 2) 0
    have hA0 : A 0 0 = 0 := by simp [A]
    have hAx0 : envX A 0 0 = 3 := by rw [hAx]; simp
    have hAxx0 : envX (envX A) 0 0 = 0 := by rw [hAxx]; simp
    have hAxxx0 : envX (envX (envX A)) 0 0 = -6 := by rw [hAxxx]; simp
    have hvy0 : partialY (v 0) 0 (π / 2) 0 = 0 := hH.incomp_zero 0 (π / 2) 0
    have hvy1 : partialY (v 1) 0 (π / 2) 0 = 0 := by
      rw [partialY_apply, deriv_eq_of_hasDerivAt (fun y' ↦ (h0 0 y' 0).2.2.2.1)
        ((Real.hasDerivAt_sin (π / 2)).const_mul _), Real.cos_pi_div_two, mul_zero]
    have hvy2 : partialY (v 2) 0 (π / 2) 0 = 0 := by
      rw [partialY_apply, deriv_eq_of_hasDerivAt (g := fun _ ↦ 0)
        (fun y' ↦ by rw [(h0 0 y' 0).2.2.2.2.2.1, hA0]; ring) (hasDerivAt_const (π / 2) 0)]
    have hdiff : (-partialY (p 3) 0 (π / 2) 0 + nsPrintedP3RHS r dr Rbar u v 0 (π / 2) 0) -
        nsResidualQ2 r dr Rbar u v p 3 0 (π / 2) 0 = 27 * √2 := by
      simp only [nsPrintedP3RHS, nsResidualQ2, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.sub_self, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, Nat.reduceLeDiff,
        ↓reduceIte, hv0, hvx0, hvy0, hu1, hvx1, hvy1, hv2, hvx2, hvy2, hv3, hA0, hAx0, hAxx0,
        hAxxx0, Real.sin_pi_div_two, Real.cos_pi_div_two, Rbar]
      ring
    rw [heq, hQ3 0 (π / 2) 0] at hdiff
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end BlownUpCahnHilliard

end Papers.arxiv_2302_06343
