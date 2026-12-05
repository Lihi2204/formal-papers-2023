/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez Contreras, "Parametric
   factorization of non linear second order differential equations", arXiv:2310.19209 (v1),
   https://arxiv.org/abs/2310.19209. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19209.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Israel–Stewart Cosmological Model via Parametric Factorization

Formalization of Section 4 of `arXiv:2310.19209v1` by Gabriel Gonzalez Contreras under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering the Israel–Stewart mixed
quadratic-linear Liénard ODE for the Hubble rate `H`, the Cruz et al. three-function
factorization, the two-function parametric factorization, the explicit polynomial-type Hubble
solution, the canonical Abel equation reduction with repaired parametric solutions, the repaired
dynamic equation, physical witnesses, and compiling counterexamples to the two Section 4 source
errata.

## Main declarations

* `Papers.arxiv_2310_19209.isDelta`, `Papers.arxiv_2310_19209.isAlpha1`,
  `Papers.arxiv_2310_19209.isAlpha2`, `Papers.arxiv_2310_19209.isAlpha3`,
  `Papers.arxiv_2310_19209.IsIsraelStewartSolOn`:
  cosmological coefficients and mixed Liénard ODE for the Hubble rate.
* `Papers.arxiv_2310_19209.IsCruzFactorSolOn`, `Papers.arxiv_2310_19209.cruzRoot`,
  `Papers.arxiv_2310_19209.isCruzFactorSolOn_iff_isIsraelStewartSolOn`:
  Cruz et al. three-function factorization and its first-order reduction.
* `Papers.arxiv_2310_19209.isPhi1`, `Papers.arxiv_2310_19209.isPhi2`,
  `Papers.arxiv_2310_19209.isParamFactorization_iff_isIsraelStewartSolOn`,
  `Papers.arxiv_2310_19209.isHubbleSol`,
  `Papers.arxiv_2310_19209.isHubbleSol_isIsraelStewart`:
  parametric factorization and explicit Hubble rate solution.
* `Papers.arxiv_2310_19209.isEta`, `Papers.arxiv_2310_19209.isParamA`,
  `Papers.arxiv_2310_19209.isParamEta`, `Papers.arxiv_2310_19209.isParamW`,
  `Papers.arxiv_2310_19209.abelCanonical_iff_abelEq`,
  `Papers.arxiv_2310_19209.isParam_abel_ode`:
  Abel reduction, canonical Abel equation, and repaired parametric Abel solutions.
* `Papers.arxiv_2310_19209.isDynamicEq_of_paramFirstOrder`,
  `Papers.arxiv_2310_19209.isDynamicEq_repaired`:
  dynamic equation for `H^(1 + α₁)` and its repaired factor `1 / 2`.
* `Papers.arxiv_2310_19209.fig3_witness_params`,
  `Papers.arxiv_2310_19209.fig4_rational_witness`,
  `Papers.arxiv_2310_19209.exists_fig4_omega`,
  `Papers.arxiv_2310_19209.erratum_eq32_counterexample`,
  `Papers.arxiv_2310_19209.erratum_eq35_counterexample`:
  concrete cosmological parameter witnesses and Section 4 errata counterexamples.

## Source correspondence

* `Parametric-Factorization-1.tex` (`arXiv:2310.19209v1`,
  Section 4):
  `\label{eq20}` (`IsIsraelStewartSolOn`), `\label{eq21}` (`isDelta`, `isAlpha1`, `isAlpha2`,
  `isAlpha3`), `\label{eq22}`–`\label{eq25}` (`IsCruzFactorSolOn`, `cruzRoot`), `\label{eq29}`
  (`isPhi1`, `isPhi2`,
  `isHubbleSol`), repaired `\label{32}` (`isEta`, `isParamA`,
  `isParamEta`, `isParamW`), `\label{eq33}`–`\label{eq34}`, repaired `\label{eq35}`
  (`isDynamicEq_repaired`), `\label{fig4}` (physical parameter witnesses).

## Formalization Notes

* In `\label{32}`, the integrand denominator is printed as `\tau^2 - \tau - A`, which yields
  `w * dw/dη = w + A * η` instead of `\label{eq31}` (`w * dw/dη = w - A * η`); the repaired
  denominator is `\tau^2 - \tau + A` (`erratum_eq32_counterexample`).
* In `\label{eq35}`, a factor `1 / 2` is omitted from the right-hand side of the dynamic equation
  for `d(H^(1 + α₁))/dt` (`erratum_eq35_counterexample`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2310_19209

/-! ### 1. Israel–Stewart Cosmological Coefficients and Mixed Liénard ODE -/

section ParametersAndODE

/-- Cosmological equation-of-state auxiliary parameter `δ(ω) = (3 / 4) * (1 + ω) / (1 / 2 + ω)`.
-/
def isDelta (ω : ℝ) : ℝ := 3 / 4 * ((1 + ω) / (1 / 2 + ω))

/-- Defining equality for `isDelta`. -/
theorem isDelta_def : isDelta = fun ω ↦ 3 / 4 * ((1 + ω) / (1 / 2 + ω)) := by rfl

/-- Evaluation lemma for `isDelta`. -/
@[simp, grind =]
theorem isDelta_apply (ω : ℝ) : isDelta ω = 3 / 4 * ((1 + ω) / (1 / 2 + ω)) := by rfl

/-- Coefficient `α₁(ω) = -3 / (2 * δ(ω))` of the quadratic damping term. -/
def isAlpha1 (ω : ℝ) : ℝ := -(3 / (2 * isDelta ω))

/-- Defining equality for `isAlpha1`. -/
theorem isAlpha1_def : isAlpha1 = fun ω ↦ -(3 / (2 * isDelta ω)) := by rfl

/-- Evaluation lemma for `isAlpha1`. -/
@[simp, grind =]
theorem isAlpha1_apply (ω : ℝ) : isAlpha1 ω = -(3 / (2 * isDelta ω)) := by rfl

/-- Coefficient `α₂(ω, ε, ξ₀)` of the linear-in-`H'` damping term. -/
def isAlpha2 (ω ε ξ₀ : ℝ) : ℝ :=
  3 / 2 + 3 * (1 + ω) - 9 / (4 * isDelta ω) * (1 + ω) + Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀

/-- Defining equality for `isAlpha2`. -/
theorem isAlpha2_def :
    isAlpha2 = fun ω ε ξ₀ ↦
      3 / 2 + 3 * (1 + ω) - 9 / (4 * isDelta ω) * (1 + ω) +
        Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀ := by rfl

/-- Evaluation lemma for `isAlpha2`. -/
@[simp, grind =]
theorem isAlpha2_apply (ω ε ξ₀ : ℝ) :
    isAlpha2 ω ε ξ₀ =
      3 / 2 + 3 * (1 + ω) - 9 / (4 * isDelta ω) * (1 + ω) +
        Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀ := by rfl

/-- Coefficient `α₃(ω, ε, ξ₀)` of the cubic potential term `H^3`. -/
def isAlpha3 (ω ε ξ₀ : ℝ) : ℝ :=
  9 / 4 * (1 + ω) + 9 / 2 * ε * (1 - ω ^ 2) * ((1 + ω) / (Real.sqrt 3 * ξ₀) - 1)

/-- Defining equality for `isAlpha3`. -/
theorem isAlpha3_def :
    isAlpha3 = fun ω ε ξ₀ ↦
      9 / 4 * (1 + ω) + 9 / 2 * ε * (1 - ω ^ 2) * ((1 + ω) / (Real.sqrt 3 * ξ₀) - 1) := by rfl

/-- Evaluation lemma for `isAlpha3`. -/
@[simp, grind =]
theorem isAlpha3_apply (ω ε ξ₀ : ℝ) :
    isAlpha3 ω ε ξ₀ =
      9 / 4 * (1 + ω) + 9 / 2 * ε * (1 - ω ^ 2) * ((1 + ω) / (Real.sqrt 3 * ξ₀) - 1) := by rfl

/-- Israel–Stewart cosmological mixed Liénard ODE
`H'' + α₁ * (H')^2 / H + α₂ * H * H' + α₃ * H^3 = 0` on `S`. -/
def IsIsraelStewartSolOn (α₁ α₂ α₃ : ℝ) (S : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsMixedLienardSolOn α₁ (fun h ↦ α₂ * h) (fun h ↦ α₃ * h ^ 3) S H

/-- Defining equality for `IsIsraelStewartSolOn`. -/
theorem isIsraelStewartSolOn_def (α₁ α₂ α₃ : ℝ) (S : Set ℝ) (H : ℝ → ℝ) :
    IsIsraelStewartSolOn α₁ α₂ α₃ S H =
      IsMixedLienardSolOn α₁ (fun h ↦ α₂ * h) (fun h ↦ α₃ * h ^ 3) S H := by rfl

/-- Equational characterization of `IsIsraelStewartSolOn`. -/
@[simp, grind =]
theorem isIsraelStewartSolOn_iff {α₁ α₂ α₃ : ℝ} {S : Set ℝ} {H : ℝ → ℝ} :
    IsIsraelStewartSolOn α₁ α₂ α₃ S H ↔
      IsMixedLienardSolOn α₁ (fun h ↦ α₂ * h) (fun h ↦ α₃ * h ^ 3) S H := Iff.rfl

/-- Restricting an Israel–Stewart solution from `S₂` to any subset `S₁ ⊆ S₂`. -/
theorem IsIsraelStewartSolOn.mono {α₁ α₂ α₃ : ℝ} {S₁ S₂ : Set ℝ} {H : ℝ → ℝ}
    (h : IsIsraelStewartSolOn α₁ α₂ α₃ S₂ H) (hsub : S₁ ⊆ S₂) :
    IsIsraelStewartSolOn α₁ α₂ α₃ S₁ H :=
  IsMixedLienardSolOn.mono h hsub

/-- Positivity of `isDelta ω` whenever `0 ≤ ω`. -/
theorem isDelta_pos {ω : ℝ} (hω : 0 ≤ ω) : 0 < isDelta ω := by
  rw [isDelta_apply]
  have h1 : 0 < 1 + ω := by linarith
  have h2 : 0 < 1 / 2 + ω := by linarith
  positivity

/-- Simplified rational formula `isAlpha1 ω = -(1 + 2 * ω) / (1 + ω)` for `0 ≤ ω`. -/
theorem isAlpha1_eq {ω : ℝ} (hω : 0 ≤ ω) : isAlpha1 ω = -(1 + 2 * ω) / (1 + ω) := by
  rw [isAlpha1_apply, isDelta_apply]
  have h1 : 1 + ω ≠ 0 := by linarith
  have h2 : 1 / 2 + ω ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- Simplified formula `1 + isAlpha1 ω = -ω / (1 + ω)` for `0 ≤ ω`. -/
theorem one_add_isAlpha1_eq {ω : ℝ} (hω : 0 ≤ ω) : 1 + isAlpha1 ω = -ω / (1 + ω) := by
  rw [isAlpha1_eq hω]
  have h1 : 1 + ω ≠ 0 := by linarith
  field_simp [h1]; ring

/-- For `0 ≤ ω`, `1 + isAlpha1 ω ≠ 0` if and only if `ω ≠ 0`. -/
theorem one_add_isAlpha1_ne_zero_iff {ω : ℝ} (hω : 0 ≤ ω) : 1 + isAlpha1 ω ≠ 0 ↔ ω ≠ 0 := by
  rw [one_add_isAlpha1_eq hω]
  have h1 : 1 + ω ≠ 0 := by linarith
  simp [h1]

/-- At `ω = 0`, the parametric shift `1 + isAlpha1 0` vanishes. -/
theorem one_add_isAlpha1_zero : 1 + isAlpha1 0 = 0 := by
  rw [one_add_isAlpha1_eq le_rfl]; norm_num

/-- Simplified formula `2 + isAlpha1 ω = 1 / (1 + ω)` for `0 ≤ ω`. -/
theorem two_add_isAlpha1_eq {ω : ℝ} (hω : 0 ≤ ω) : 2 + isAlpha1 ω = 1 / (1 + ω) := by
  rw [isAlpha1_eq hω]
  have h1 : 1 + ω ≠ 0 := by linarith
  field_simp [h1]; ring

/-- Positivity of `2 + isAlpha1 ω` whenever `0 ≤ ω`. -/
theorem two_add_isAlpha1_pos {ω : ℝ} (hω : 0 ≤ ω) : 0 < 2 + isAlpha1 ω := by
  rw [two_add_isAlpha1_eq hω]
  have h1 : 0 < 1 + ω := by linarith
  positivity

/-- Simplified identity `isAlpha2 ω ε ξ₀ = 3 + √3 * ε * (1 - ω ^ 2) / ξ₀` for `0 ≤ ω`. -/
theorem isAlpha2_eq {ω ε ξ₀ : ℝ} (hω : 0 ≤ ω) :
    isAlpha2 ω ε ξ₀ = 3 + Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀ := by
  rw [isAlpha2_apply, isDelta_apply]
  have h1 : 1 + ω ≠ 0 := by linarith
  have h2 : 1 / 2 + ω ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- Positivity of `isAlpha2 ω ε ξ₀` for `0 ≤ ω ≤ 1`, `0 ≤ ε`, and `0 < ξ₀`. -/
theorem isAlpha2_pos {ω ε ξ₀ : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) (hε : 0 ≤ ε) (hξ : 0 < ξ₀) :
    0 < isAlpha2 ω ε ξ₀ := by
  rw [isAlpha2_eq hω₀]
  have h1 : 0 ≤ 1 - ω ^ 2 := by nlinarith
  have h2 : 0 ≤ Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀ := by positivity
  linarith

/-- Exact cancellation formula for the cosmological discriminant. -/
theorem isDiscr_isAlpha_eq {ω ε ξ₀ : ℝ} (hω : 0 ≤ ω) (hξ : ξ₀ ≠ 0) :
    (isAlpha2 ω ε ξ₀) ^ 2 - 4 * isAlpha3 ω ε ξ₀ * (2 + isAlpha1 ω) =
      (Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀) ^ 2 + 18 * ε * (1 - ω) := by
  rw [isAlpha2_eq hω, isAlpha3_apply, two_add_isAlpha1_eq hω]
  have h1 : 1 + ω ≠ 0 := by linarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h1, hξ, hsqrt_ne]
  ring_nf
  have hsq3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  rw [hsq, hsq3]
  ring

/-- Strict positivity of the cosmological discriminant for `0 ≤ ω < 1`, `0 < ε`, and `ξ₀ ≠ 0`.
-/
theorem isDiscr_isAlpha_pos {ω ε ξ₀ : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) (hε : 0 < ε)
    (hξ : ξ₀ ≠ 0) :
    0 < (isAlpha2 ω ε ξ₀) ^ 2 - 4 * isAlpha3 ω ε ξ₀ * (2 + isAlpha1 ω) := by
  rw [isDiscr_isAlpha_eq hω₀ hξ]
  have hsq : 0 ≤ (Real.sqrt 3 * ε * (1 - ω ^ 2) / ξ₀) ^ 2 := sq_nonneg _
  have hrem : 0 < 18 * ε * (1 - ω) := by nlinarith
  linarith

end ParametersAndODE

/-! ### 2. Cruz et al. Three-Function Factorization -/

section CruzFactorization

/-- Cruz et al. three-function factorization predicate
`(D + α₁ * H' / H - a₁⁻¹ * H) (D - a₁ * α₃ * H) H = 0` on `S`. -/
def IsCruzFactorSolOn (α₁ α₃ a₁ : ℝ) (S : Set ℝ) (H : ℝ → ℝ) : Prop :=
  ∃ H' z' : ℝ → ℝ, ∀ t ∈ S, H t ≠ 0 ∧ HasDerivWithinAt H (H' t) S t ∧
    HasDerivWithinAt (fun u ↦ H' u - a₁ * α₃ * H u ^ 2) (z' t) S t ∧
    z' t + α₁ * (H' t / H t) * (H' t - a₁ * α₃ * H t ^ 2) -
      a₁⁻¹ * H t * (H' t - a₁ * α₃ * H t ^ 2) = 0

/-- Defining equality for `IsCruzFactorSolOn`. -/
theorem isCruzFactorSolOn_def (α₁ α₃ a₁ : ℝ) (S : Set ℝ) (H : ℝ → ℝ) :
    IsCruzFactorSolOn α₁ α₃ a₁ S H =
      (∃ H' z' : ℝ → ℝ, ∀ t ∈ S, H t ≠ 0 ∧ HasDerivWithinAt H (H' t) S t ∧
        HasDerivWithinAt (fun u ↦ H' u - a₁ * α₃ * H u ^ 2) (z' t) S t ∧
        z' t + α₁ * (H' t / H t) * (H' t - a₁ * α₃ * H t ^ 2) -
          a₁⁻¹ * H t * (H' t - a₁ * α₃ * H t ^ 2) = 0) := by rfl

/-- Equational characterization of `IsCruzFactorSolOn`. -/
@[simp, grind =]
theorem isCruzFactorSolOn_iff {α₁ α₃ a₁ : ℝ} {S : Set ℝ} {H : ℝ → ℝ} :
    IsCruzFactorSolOn α₁ α₃ a₁ S H ↔
      ∃ H' z' : ℝ → ℝ, ∀ t ∈ S, H t ≠ 0 ∧ HasDerivWithinAt H (H' t) S t ∧
        HasDerivWithinAt (fun u ↦ H' u - a₁ * α₃ * H u ^ 2) (z' t) S t ∧
        z' t + α₁ * (H' t / H t) * (H' t - a₁ * α₃ * H t ^ 2) -
          a₁⁻¹ * H t * (H' t - a₁ * α₃ * H t ^ 2) = 0 := Iff.rfl

/-- Quadratic root parameter `a₁` for the Cruz et al. factorization with sign choice `s ∈ {1,
-1}`. -/
def cruzRoot (s α₁ α₂ α₃ : ℝ) : ℝ :=
  (-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * α₃ * (2 + α₁))

/-- Defining equality for `cruzRoot`. -/
theorem cruzRoot_def (s α₁ α₂ α₃ : ℝ) :
    cruzRoot s α₁ α₂ α₃ =
      (-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * α₃ * (2 + α₁)) := by rfl

/-- Evaluation lemma for `cruzRoot`. -/
@[simp, grind =]
theorem cruzRoot_apply (s α₁ α₂ α₃ : ℝ) :
    cruzRoot s α₁ α₂ α₃ =
      (-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * α₃ * (2 + α₁)) := by rfl

/-- `cruzRoot s α₁ α₂ α₃` solves `α₃ * (2 + α₁) * a₁^2 + α₂ * a₁ + 1 = 0`. -/
theorem cruzRoot_sq_eq {s α₁ α₂ α₃ : ℝ} (hs : s ^ 2 = 1) (hα₃ : α₃ ≠ 0) (hα₁₂ : 2 + α₁ ≠ 0)
    (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)) :
    α₃ * (2 + α₁) * (cruzRoot s α₁ α₂ α₃) ^ 2 + α₂ * cruzRoot s α₁ α₂ α₃ + 1 = 0 := by
  rw [cruzRoot_apply]
  set d := α₂ ^ 2 - 4 * α₃ * (2 + α₁)
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hΔ
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    · field_simp [hα₃, hα₁₂]
      ring_nf
      rw [hsq]; dsimp [d]; ring

/-- Any valid `cruzRoot` is nonzero since the constant term of its quadratic is `1`. -/
theorem cruzRoot_ne_zero {s α₁ α₂ α₃ : ℝ} (hs : s ^ 2 = 1) (hα₃ : α₃ ≠ 0) (hα₁₂ : 2 + α₁ ≠ 0)
    (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)) :
    cruzRoot s α₁ α₂ α₃ ≠ 0 := by
  intro h0
  have hq := cruzRoot_sq_eq hs hα₃ hα₁₂ hΔ
  rw [h0] at hq
  norm_num at hq

/-- Equivalence between the Cruz et al. three-function factorization and `IsIsraelStewartSolOn` on
an open set `S` for twice-differentiable nonvanishing `H`. -/
theorem isCruzFactorSolOn_iff_isIsraelStewartSolOn {α₁ α₂ α₃ a₁ : ℝ} {S : Set ℝ}
    (hS : IsOpen S) (ha₁ : a₁ ≠ 0) (hquad : α₃ * (2 + α₁) * a₁ ^ 2 + α₂ * a₁ + 1 = 0)
    {H : ℝ → ℝ} (hHne : ∀ t ∈ S, H t ≠ 0)
    (hH2 : ∃ H' H'' : ℝ → ℝ,
      ∀ t ∈ S, HasDerivWithinAt H (H' t) S t ∧ HasDerivWithinAt H' (H'' t) S t) :
    IsCruzFactorSolOn α₁ α₃ a₁ S H ↔ IsIsraelStewartSolOn α₁ α₂ α₃ S H := by
  rcases hH2 with ⟨H', H'', hH⟩
  have hz_exp : ∀ t ∈ S, HasDerivWithinAt (fun u ↦ H' u - a₁ * α₃ * H u ^ 2)
      (H'' t - 2 * a₁ * α₃ * H t * H' t) S t := fun t ht ↦ by
    have hpow : HasDerivWithinAt (fun u ↦ H u ^ 2) (2 * H t * H' t) S t :=
      ((hH t ht).1.pow 2).congr_deriv (by ring)
    exact ((hH t ht).2.sub (hpow.const_mul (a₁ * α₃))).congr_deriv (by ring)
  constructor
  · rintro ⟨w', z', hw⟩
    refine (isIsraelStewartSolOn_iff).mpr ((isMixedLienardSolOn_iff).mpr ⟨H', fun t ht ↦ ?_⟩)
    have hw_eq : EqOn w' H' S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hw s hs).2.1 (hH s hs).1
    have hz_d : HasDerivWithinAt (fun u ↦ H' u - a₁ * α₃ * H u ^ 2) (z' t) S t :=
      (hw t ht).2.2.1.congr (fun s hs ↦ by rw [hw_eq hs]) (by rw [hw_eq ht])
    have hz_eq : z' t = H'' t - 2 * a₁ * α₃ * H t * H' t :=
      (hS.uniqueDiffWithinAt ht).eq_deriv S hz_d (hz_exp t ht)
    have hres := (hw t ht).2.2.2
    rw [hz_eq, hw_eq ht] at hres
    have hHt : H t ≠ 0 := hHne t ht
    have hH''_eq : H'' t = -(α₁ * (H' t) ^ 2 / H t + α₂ * H t * H' t + α₃ * H t ^ 3) := by
      have hsc : a₁ * H t * (H'' t + α₁ * (H' t) ^ 2 / H t + α₂ * H t * H' t + α₃ * H t ^ 3) =
          a₁ * H t * (H'' t - 2 * a₁ * α₃ * H t * H' t +
            α₁ * (H' t / H t) * (H' t - a₁ * α₃ * H t ^ 2) -
            a₁⁻¹ * H t * (H' t - a₁ * α₃ * H t ^ 2)) +
          H t ^ 2 * H' t * (α₃ * (2 + α₁) * a₁ ^ 2 + α₂ * a₁ + 1) := by
        field_simp [ha₁, hHt]; ring
      rw [hres, hquad, mul_zero, mul_zero, add_zero] at hsc
      linarith [(mul_eq_zero.mp hsc).resolve_left (mul_ne_zero ha₁ hHt)]
    exact ⟨hHt, (hH t ht).1, by rw [← hH''_eq]; exact (hH t ht).2⟩
  · intro his
    rcases (isMixedLienardSolOn_iff).mp ((isIsraelStewartSolOn_iff).mp his) with ⟨w', hw⟩
    refine (isCruzFactorSolOn_iff).mpr
      ⟨w', fun t ↦ H'' t - 2 * a₁ * α₃ * H t * w' t, fun t ht ↦ ?_⟩
    have hHt : H t ≠ 0 := hHne t ht
    have hw_eq : EqOn w' H' S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hw s hs).2.1 (hH s hs).1
    have hH''_eq : H'' t = -(α₁ * (w' t) ^ 2 / H t + α₂ * H t * w' t + α₃ * H t ^ 3) :=
      (hS.uniqueDiffWithinAt ht).eq_deriv S (hH t ht).2
        ((hw t ht).2.2.congr (fun s hs ↦ (hw_eq hs).symm) (hw_eq ht).symm)
    refine ⟨hHt, (hw t ht).2.1, ?_, ?_⟩
    · exact ((hz_exp t ht).congr (fun s hs ↦ by rw [hw_eq hs])
        (by rw [hw_eq ht])).congr_deriv (by dsimp only; rw [hw_eq ht])
    · have hzero : H'' t + α₁ * (w' t) ^ 2 / H t + α₂ * H t * w' t + α₃ * H t ^ 3 = 0 := by
        linarith [hH''_eq]
      have hsc : a₁ * H t * (H'' t - 2 * a₁ * α₃ * H t * w' t +
          α₁ * (w' t / H t) * (w' t - a₁ * α₃ * H t ^ 2) -
          a₁⁻¹ * H t * (w' t - a₁ * α₃ * H t ^ 2)) =
          a₁ * H t * (H'' t + α₁ * (w' t) ^ 2 / H t + α₂ * H t * w' t + α₃ * H t ^ 3) -
          H t ^ 2 * w' t * (α₃ * (2 + α₁) * a₁ ^ 2 + α₂ * a₁ + 1) := by
        field_simp [ha₁, hHt]; ring
      rw [hzero, hquad, mul_zero, mul_zero, sub_zero] at hsc
      exact (mul_eq_zero.mp hsc).resolve_left (mul_ne_zero ha₁ hHt)

/-- Any nonvanishing solution of `H' - a₁ * α₃ * H^2 = 0` on `S` solves `IsCruzFactorSolOn`. -/
theorem isCruzFactorSolOn_of_cruzFirstOrder {α₁ α₃ a₁ : ℝ} {S : Set ℝ} {H : ℝ → ℝ}
    (hH : ∀ t ∈ S, H t ≠ 0 ∧ HasDerivWithinAt H (a₁ * α₃ * H t ^ 2) S t) :
    IsCruzFactorSolOn α₁ α₃ a₁ S H := by
  refine (isCruzFactorSolOn_iff).mpr ⟨fun t ↦ a₁ * α₃ * H t ^ 2, fun _ ↦ 0, fun t ht ↦ ?_⟩
  have hcon : EqOn (fun u ↦ a₁ * α₃ * H u ^ 2 - a₁ * α₃ * H u ^ 2) (fun _ ↦ 0) S :=
    fun _ _ ↦ sub_self _
  exact ⟨(hH t ht).1, (hH t ht).2, (hasDerivWithinAt_const t S 0).congr hcon (hcon ht), by simp⟩

/-- Any nonvanishing solution of `H' - a₁ * α₃ * H^2 = 0` on `S` solves `IsIsraelStewartSolOn`
whenever `α₃ * (2 + α₁) * a₁^2 + α₂ * a₁ + 1 = 0`. -/
theorem isIsraelStewartSolOn_of_cruzFirstOrder {α₁ α₂ α₃ a₁ : ℝ} {S : Set ℝ} {H : ℝ → ℝ}
    (hquad : α₃ * (2 + α₁) * a₁ ^ 2 + α₂ * a₁ + 1 = 0)
    (hH : ∀ t ∈ S, H t ≠ 0 ∧ HasDerivWithinAt H (a₁ * α₃ * H t ^ 2) S t) :
    IsIsraelStewartSolOn α₁ α₂ α₃ S H := by
  refine (isIsraelStewartSolOn_iff).mpr
    ((isMixedLienardSolOn_iff).mpr ⟨fun t ↦ a₁ * α₃ * H t ^ 2, fun t ht ↦ ?_⟩)
  have hHt : H t ≠ 0 := (hH t ht).1
  have hpow : HasDerivWithinAt (fun u ↦ H u ^ 2) (2 * H t * (a₁ * α₃ * H t ^ 2)) S t :=
    ((hH t ht).2.pow 2).congr_deriv (by ring)
  have hd : HasDerivWithinAt (fun u ↦ a₁ * α₃ * H u ^ 2) (2 * a₁ ^ 2 * α₃ ^ 2 * H t ^ 3) S t :=
    (hpow.const_mul (a₁ * α₃)).congr_deriv (by ring)
  refine ⟨hHt, (hH t ht).2, hd.congr_deriv ?_⟩
  have hid : 2 * a₁ ^ 2 * α₃ ^ 2 * H t ^ 3 +
      (α₁ * (a₁ * α₃ * H t ^ 2) ^ 2 / H t + α₂ * H t * (a₁ * α₃ * H t ^ 2) + α₃ * H t ^ 3) =
      α₃ * H t ^ 3 * (α₃ * (2 + α₁) * a₁ ^ 2 + α₂ * a₁ + 1) := by
    field_simp [hHt]; ring
  rw [hquad, mul_zero] at hid
  linarith

end CruzFactorization

/-! ### 3. Parametric Factorization and Explicit Hubble Solution -/

section ParametricAndHubble

/-- First parametric factor function `φ₁(H)` for the Israel–Stewart equation. -/
def isPhi1 (s α₁ α₂ α₃ : ℝ) (H : ℝ) : ℝ :=
  (1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁))) * H

/-- Defining equality for `isPhi1`. -/
theorem isPhi1_def (s α₁ α₂ α₃ : ℝ) :
    isPhi1 s α₁ α₂ α₃ = fun H ↦
      (1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁))) * H := by
  rfl

/-- Evaluation lemma for `isPhi1`. -/
@[simp, grind =]
theorem isPhi1_apply (s α₁ α₂ α₃ H : ℝ) :
    isPhi1 s α₁ α₂ α₃ H =
      (1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁))) * H := by
  rfl

/-- Second parametric factor function `φ₂(H)` for the Israel–Stewart equation. -/
def isPhi2 (s α₁ α₂ α₃ : ℝ) (H : ℝ) : ℝ :=
  2 * α₃ * (2 + α₁) / (-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) * H

/-- Defining equality for `isPhi2`. -/
theorem isPhi2_def (s α₁ α₂ α₃ : ℝ) :
    isPhi2 s α₁ α₂ α₃ = fun H ↦
      2 * α₃ * (2 + α₁) / (-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) * H := by rfl

/-- Evaluation lemma for `isPhi2`. -/
@[simp, grind =]
theorem isPhi2_apply (s α₁ α₂ α₃ H : ℝ) :
    isPhi2 s α₁ α₂ α₃ H =
      2 * α₃ * (2 + α₁) / (-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) * H := by rfl

/-- Explicit polynomial-type Hubble rate solution `H(t) = A / (t - (t₀ - A / H₀))`. -/
def isHubbleSol (A t₀ H₀ t : ℝ) : ℝ := A / (t - (t₀ - A / H₀))

/-- Defining equality for `isHubbleSol`. -/
theorem isHubbleSol_def (A t₀ H₀ : ℝ) :
    isHubbleSol A t₀ H₀ = fun t ↦ A / (t - (t₀ - A / H₀)) := by rfl

/-- Evaluation lemma for `isHubbleSol`. -/
@[simp, grind =]
theorem isHubbleSol_apply (A t₀ H₀ t : ℝ) :
    isHubbleSol A t₀ H₀ t = A / (t - (t₀ - A / H₀)) := by rfl

/-- Nonvanishing of `-α₂ + s * √Δ` whenever `α₃ ≠ 0`, `2 + α₁ ≠ 0`, `s^2 = 1`, and `0 ≤ Δ`. -/
theorem isDiscr_root_ne_zero {s α₁ α₂ α₃ : ℝ} (hs : s ^ 2 = 1) (hα₃ : α₃ ≠ 0)
    (hα₁₂ : 2 + α₁ ≠ 0) (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)) :
    -α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) ≠ 0 := by
  intro hr
  have hsq := congrArg (· ^ 2) (show s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) = α₂ by linarith)
  rw [mul_pow, hs, one_mul, Real.sq_sqrt hΔ] at hsq
  exact (mul_ne_zero hα₃ hα₁₂) (by linarith)

/-- Derivative of `isPhi1 s α₁ α₂ α₃` at any point `u`. -/
theorem hasDerivAt_isPhi1 (s α₁ α₂ α₃ u : ℝ) :
    HasDerivAt (isPhi1 s α₁ α₂ α₃)
      ((1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁)))) u := by
  rw [isPhi1_def]
  simpa using (hasDerivAt_id u).const_mul
    ((1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁))))

/-- First parametric factorization condition for `(isPhi1, isPhi2)` against `F(u) = α₂ * u`. -/
theorem isPhi1_paramCond1 {s α₁ α₂ α₃ : ℝ} (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hs : s ^ 2 = 1) (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁))
    (hr : -α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) ≠ 0) (u : ℝ) :
    isPhi1 s α₁ α₂ α₃ u + isPhi2 s α₁ α₂ α₃ u +
        u / (α₁ + 1) *
          ((1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁)))) =
      -(α₂ * u) := by
  rw [isPhi1_apply, isPhi2_apply]
  have h1' : α₁ + 1 ≠ 0 := by rwa [add_comm]
  set d := α₂ ^ 2 - 4 * α₃ * (2 + α₁)
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hΔ
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · have hr' : -α₂ + Real.sqrt d ≠ 0 := by simpa only [one_mul] using hr
    field_simp [h1, h1', h2, hr']
    ring_nf
    rw [hsq]; dsimp [d]; ring
  · have hr' : -α₂ + -Real.sqrt d ≠ 0 := by simpa only [neg_one_mul] using hr
    field_simp [h1, h1', h2, hr']
    ring_nf
    rw [hsq]; dsimp [d]; ring

/-- Second parametric factorization condition for `(isPhi1, isPhi2)` against `G(u) = α₃ * u^3`. -/
theorem isPhi1_paramCond2 {s α₁ α₂ α₃ : ℝ} (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hr : -α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) ≠ 0) (u : ℝ) :
    u / (α₁ + 1) * (isPhi1 s α₁ α₂ α₃ u * isPhi2 s α₁ α₂ α₃ u) = α₃ * u ^ 3 := by
  rw [isPhi1_apply, isPhi2_apply]
  have h1' : α₁ + 1 ≠ 0 := by rwa [add_comm]
  field_simp [h1, h1', h2, hr]; ring

/-- Equivalence between the parametric second-order factorization with `(isPhi1, isPhi2)` and
`IsIsraelStewartSolOn` on an open set `S` for positive twice-differentiable `H`. -/
theorem isParamFactorization_iff_isIsraelStewartSolOn {s α₁ α₂ α₃ : ℝ}
    (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0) (hs : s ^ 2 = 1)
    (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁))
    (hr : -α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {H : ℝ → ℝ} (hxpos : ∀ t ∈ S, 0 < H t)
    (hx2 : ∃ H' H'' : ℝ → ℝ,
      ∀ t ∈ S, HasDerivWithinAt H (H' t) S t ∧ HasDerivWithinAt H' (H'' t) S t) :
    IsSecondOrderFactorSolOn H (isPhi1 s α₁ α₂ α₃) (isPhi2 s α₁ α₂ α₃)
        (fun t ↦ (H t) ^ (1 + α₁)) S ↔
      IsIsraelStewartSolOn α₁ α₂ α₃ S H := by
  have h1' : α₁ + 1 ≠ 0 := by rwa [add_comm]
  have hexp : (fun t ↦ (H t) ^ (1 + α₁)) = (fun t ↦ (H t) ^ (α₁ + 1)) := by
    ext t; rw [add_comm]
  rw [hexp, isIsraelStewartSolOn_iff]
  exact paramFactorization_iff_isMixedLienardSolOn h1' hS
    (fun u _ ↦ hasDerivAt_isPhi1 s α₁ α₂ α₃ u)
    (fun u _ ↦ isPhi1_paramCond1 h1 h2 hs hΔ hr u)
    (fun u _ ↦ isPhi1_paramCond2 h1 h2 hr u) hxpos hx2

/-- Identification `isPhi1 s α₁ α₂ α₃ H = (1 + α₁) * (cruzRoot s α₁ α₂ α₃ * α₃) * H`. -/
theorem isPhi1_eq_cruzRoot_mul {s α₁ α₂ α₃ : ℝ} (h2 : 2 + α₁ ≠ 0) (hα₃ : α₃ ≠ 0) (H : ℝ) :
    isPhi1 s α₁ α₂ α₃ H = (1 + α₁) * (cruzRoot s α₁ α₂ α₃ * α₃) * H := by
  rw [isPhi1_apply, cruzRoot_apply]
  field_simp [h2, hα₃]

/-- First-order factor derivative identity `(D - φ₁(H)) H^(1 + α₁) = H^α₁ * (1 + α₁) * (H' -
a₁ * α₃ * H^2)`. -/
theorem hasDerivWithinAt_isFirstOrder_eq {s α₁ α₂ α₃ : ℝ} (h2 : 2 + α₁ ≠ 0) (hα₃ : α₃ ≠ 0)
    {H H' : ℝ → ℝ} {S : Set ℝ} {t : ℝ} (hHt : 0 < H t)
    (hHd : HasDerivWithinAt H (H' t) S t) :
    HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁)) ((1 + α₁) * (H t) ^ α₁ * H' t) S t ∧
      (1 + α₁) * (H t) ^ α₁ * H' t - isPhi1 s α₁ α₂ α₃ (H t) * (H t) ^ (1 + α₁) =
        (H t) ^ α₁ * (1 + α₁) * (H' t - cruzRoot s α₁ α₂ α₃ * α₃ * (H t) ^ 2) := by
  have hpow : HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁)) ((1 + α₁) * (H t) ^ α₁ * H' t) S t :=
    ((Real.hasDerivAt_rpow_const (p := 1 + α₁) (Or.inl hHt.ne')).comp_hasDerivWithinAt t
      hHd).congr_deriv (by rw [show 1 + α₁ - 1 = α₁ by ring])
  refine ⟨hpow, ?_⟩
  rw [isPhi1_eq_cruzRoot_mul h2 hα₃, show (H t) ^ (1 + α₁) = (H t) ^ α₁ * H t by
    rw [add_comm, Real.rpow_add hHt, Real.rpow_one]]
  ring

/-- Equivalence between `(D - isPhi1) H^(1 + α₁) = 0` and `H' - a₁ * α₃ * H^2 = 0` for `H > 0`.
-/
theorem isParamFirstOrder_iff_cruzFirstOrder {s α₁ α₂ α₃ : ℝ}
    (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0) (hα₃ : α₃ ≠ 0)
    {S : Set ℝ} {H : ℝ → ℝ} (hxpos : ∀ t ∈ S, 0 < H t) :
    IsFirstOrderFactorSolOn H (isPhi1 s α₁ α₂ α₃) (fun t ↦ (H t) ^ (1 + α₁)) S ↔
      ∃ H' : ℝ → ℝ, ∀ t ∈ S, HasDerivWithinAt H (H' t) S t ∧
        H' t - cruzRoot s α₁ α₂ α₃ * α₃ * (H t) ^ 2 = 0 := by
  have h1' : α₁ + 1 ≠ 0 := by rwa [add_comm]
  have hexp : (fun t ↦ (H t) ^ (1 + α₁)) = (fun t ↦ (H t) ^ (α₁ + 1)) := by
    ext t; rw [add_comm]
  rw [hexp, paramFirstOrder_iff h1' hxpos]
  constructor <;> rintro ⟨H', hH⟩ <;> refine ⟨H', fun t ht ↦ ⟨(hH t ht).1, ?_⟩⟩
  · have hlin := (hH t ht).2
    rw [isPhi1_eq_cruzRoot_mul h2 hα₃] at hlin
    exact sub_eq_zero.mpr (by rw [hlin]; field_simp [h1']; ring)
  · have heq := sub_eq_zero.mp (hH t ht).2
    rw [isPhi1_eq_cruzRoot_mul h2 hα₃, heq]
    field_simp [h1']; ring

/-- Value of `isHubbleSol A t₀ H₀` at `t₀` equals `H₀` when `A ≠ 0` and `H₀ ≠ 0`. -/
theorem isHubbleSol_at_t0 {A t₀ H₀ : ℝ} (hA : A ≠ 0) (hH₀ : H₀ ≠ 0) :
    isHubbleSol A t₀ H₀ t₀ = H₀ := by
  rw [isHubbleSol_apply]; field_simp [hA, hH₀]; ring

/-- The positivity locus `{t | 0 < isHubbleSol A t₀ H₀ t}` is open in `ℝ`. -/
theorem isOpen_isHubbleSol_pos (A t₀ H₀ : ℝ) : IsOpen {t | 0 < isHubbleSol A t₀ H₀ t} := by
  set c : ℝ := t₀ - A / H₀
  have hset : {t | 0 < isHubbleSol A t₀ H₀ t} =
      if 0 < A then Ioi c else if A < 0 then Iio c else ∅ := by
    ext t
    simp only [mem_ofPred_eq, isHubbleSol_apply]
    rcases lt_trichotomy A 0 with hAn | rfl | hAp
    · have h1 : ¬ 0 < A := by linarith
      simp only [h1, ↓reduceIte, hAn, mem_Iio]
      exact ⟨fun h ↦ by
          by_contra hge
          linarith [div_nonpos_of_nonpos_of_nonneg hAn.le (show 0 ≤ t - c by linarith)],
        fun hlt ↦ div_pos_of_neg_of_neg hAn (show t - c < 0 by linarith)⟩
    · simp
    · simp only [hAp, ↓reduceIte, mem_Ioi]
      exact ⟨fun h ↦ by
          by_contra hle
          linarith [div_nonpos_of_nonneg_of_nonpos hAp.le (show t - c ≤ 0 by linarith)],
        fun hgt ↦ div_pos hAp (show 0 < t - c by linarith)⟩
  rw [hset]
  split_ifs <;> [exact isOpen_Ioi; exact isOpen_Iio; exact isOpen_empty]

/-- `t₀` lies in `{t | 0 < isHubbleSol A t₀ H₀ t}` whenever `A ≠ 0` and `0 < H₀`. -/
theorem t0_mem_isHubbleSol_pos {A t₀ H₀ : ℝ} (hA : A ≠ 0) (hH₀ : 0 < H₀) :
    t₀ ∈ {t | 0 < isHubbleSol A t₀ H₀ t} := by
  change 0 < isHubbleSol A t₀ H₀ t₀
  rwa [isHubbleSol_at_t0 hA hH₀.ne']

/-- Any `t` in `{t | 0 < isHubbleSol A t₀ H₀ t}` avoids the pole and satisfies `A ≠ 0`. -/
theorem isHubbleSol_pos_ne_pole {A t₀ H₀ t : ℝ} (ht : 0 < isHubbleSol A t₀ H₀ t) :
    A ≠ 0 ∧ t - (t₀ - A / H₀) ≠ 0 := by
  rw [isHubbleSol_apply] at ht
  exact ⟨fun hA ↦ by rw [hA, zero_div] at ht; linarith,
    fun hden ↦ by rw [hden, div_zero] at ht; linarith⟩

/-- Derivative of `isHubbleSol A t₀ H₀` away from its pole. -/
theorem hasDerivAt_isHubbleSol {A t₀ H₀ t : ℝ} (ht : t - (t₀ - A / H₀) ≠ 0) :
    HasDerivAt (isHubbleSol A t₀ H₀) (-(A / (t - (t₀ - A / H₀)) ^ 2)) t := by
  rw [isHubbleSol_def]
  have hd : HasDerivAt (fun u ↦ u - (t₀ - A / H₀)) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (t₀ - A / H₀)
  refine ((hd.fun_inv ht).const_mul A).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    |>.congr_deriv ?_
  · simp [div_eq_mul_inv]
  · ring

/-- `isHubbleSol (-(a₁ * α₃)⁻¹) t₀ H₀` satisfies `H' = a₁ * α₃ * H^2` away from its pole. -/
theorem hasDerivAt_isHubbleSol_ode {a₁ α₃ t₀ H₀ t : ℝ} (ha₁ : a₁ ≠ 0) (hα₃ : α₃ ≠ 0)
    (ht : t - (t₀ - -(a₁ * α₃)⁻¹ / H₀) ≠ 0) :
    HasDerivAt (isHubbleSol (-(a₁ * α₃)⁻¹) t₀ H₀)
      (a₁ * α₃ * (isHubbleSol (-(a₁ * α₃)⁻¹) t₀ H₀ t) ^ 2) t := by
  refine (hasDerivAt_isHubbleSol ht).congr_deriv ?_
  rw [isHubbleSol_apply]
  field_simp [ha₁, hα₃, ht]

/-- `isHubbleSol` satisfies `(D - isPhi1) H^(1 + α₁) = 0` on `{t | 0 < isHubbleSol A t₀ H₀ t}`.
-/
theorem isHubbleSol_firstOrder {s α₁ α₂ α₃ t₀ H₀ : ℝ}
    (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0) (hs : s ^ 2 = 1) (hα₃ : α₃ ≠ 0)
    (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)) :
    let a₁ := cruzRoot s α₁ α₂ α₃
    let A := -(a₁ * α₃)⁻¹
    let H := isHubbleSol A t₀ H₀
    IsFirstOrderFactorSolOn H (isPhi1 s α₁ α₂ α₃) (fun t ↦ (H t) ^ (1 + α₁)) {t | 0 < H t} := by
  intro a₁ A H
  have ha₁ : a₁ ≠ 0 := cruzRoot_ne_zero hs hα₃ h2 hΔ
  refine (isParamFirstOrder_iff_cruzFirstOrder h1 h2 hα₃ (fun _ ht ↦ ht)).mpr ?_
  exact ⟨fun t ↦ a₁ * α₃ * (H t) ^ 2, fun t ht ↦
    ⟨(hasDerivAt_isHubbleSol_ode ha₁ hα₃ (isHubbleSol_pos_ne_pole ht).2).hasDerivWithinAt,
      sub_self _⟩⟩

/-- `isHubbleSol` satisfies `(D - isPhi2) (D - isPhi1) H^(1 + α₁) = 0` on `{t | 0 < H t}`. -/
theorem isHubbleSol_secondOrder {s α₁ α₂ α₃ t₀ H₀ : ℝ}
    (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0) (hs : s ^ 2 = 1) (hα₃ : α₃ ≠ 0)
    (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)) :
    let a₁ := cruzRoot s α₁ α₂ α₃
    let A := -(a₁ * α₃)⁻¹
    let H := isHubbleSol A t₀ H₀
    IsSecondOrderFactorSolOn H (isPhi1 s α₁ α₂ α₃) (isPhi2 s α₁ α₂ α₃)
      (fun t ↦ (H t) ^ (1 + α₁)) {t | 0 < H t} :=
  (isHubbleSol_firstOrder h1 h2 hs hα₃ hΔ).isSecondOrderFactorSolOn (isPhi2 s α₁ α₂ α₃)

/-- `isHubbleSol` solves `IsIsraelStewartSolOn α₁ α₂ α₃` on `{t | 0 < isHubbleSol A t₀ H₀ t}`. -/
theorem isHubbleSol_isIsraelStewart {s α₁ α₂ α₃ t₀ H₀ : ℝ}
    (h2 : 2 + α₁ ≠ 0) (hs : s ^ 2 = 1) (hα₃ : α₃ ≠ 0)
    (hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)) :
    let a₁ := cruzRoot s α₁ α₂ α₃
    let A := -(a₁ * α₃)⁻¹
    let H := isHubbleSol A t₀ H₀
    IsIsraelStewartSolOn α₁ α₂ α₃ {t | 0 < H t} H := by
  intro a₁ A H
  have ha₁ : a₁ ≠ 0 := cruzRoot_ne_zero hs hα₃ h2 hΔ
  refine isIsraelStewartSolOn_of_cruzFirstOrder (cruzRoot_sq_eq hs hα₃ h2 hΔ) fun t ht ↦ ?_
  exact ⟨ht.ne',
    (hasDerivAt_isHubbleSol_ode ha₁ hα₃ (isHubbleSol_pos_ne_pole ht).2).hasDerivWithinAt⟩

end ParametricAndHubble

/-! ### 4. Abel Reduction and Repaired Parametric Solution -/

section AbelAndParametric

/-- Canonical Abel coordinate `η(H) = (α₂ / (2 + α₁)) * H ^ (2 + α₁)`. -/
def isEta (α₁ α₂ H : ℝ) : ℝ := α₂ / (2 + α₁) * H ^ (2 + α₁)

/-- Defining equality for `isEta`. -/
theorem isEta_def (α₁ α₂ : ℝ) : isEta α₁ α₂ = fun H ↦ α₂ / (2 + α₁) * H ^ (2 + α₁) := by rfl

/-- Evaluation lemma for `isEta`. -/
@[simp, grind =]
theorem isEta_apply (α₁ α₂ H : ℝ) : isEta α₁ α₂ H = α₂ / (2 + α₁) * H ^ (2 + α₁) := by rfl

/-- Canonical Abel parameter `A = α₃ * (2 + α₁) / α₂ ^ 2`. -/
def isParamA (α₁ α₂ α₃ : ℝ) : ℝ := α₃ * (2 + α₁) / α₂ ^ 2

/-- Defining equality for `isParamA`. -/
theorem isParamA_def : isParamA = fun α₁ α₂ α₃ ↦ α₃ * (2 + α₁) / α₂ ^ 2 := by rfl

/-- Evaluation lemma for `isParamA`. -/
@[simp, grind =]
theorem isParamA_apply (α₁ α₂ α₃ : ℝ) : isParamA α₁ α₂ α₃ = α₃ * (2 + α₁) / α₂ ^ 2 := by rfl

/-- Repaired parametric coordinate `η(τ) = C * exp(-∫ s in τ₀..τ, s / (s^2 - s + A))`. -/
def isParamEta (A C τ₀ τ : ℝ) : ℝ :=
  C * Real.exp (-(∫ s in τ₀..τ, s / (s ^ 2 - s + A)))

/-- Defining equality for `isParamEta`. -/
theorem isParamEta_def (A C τ₀ : ℝ) :
    isParamEta A C τ₀ = fun τ ↦ C * Real.exp (-(∫ s in τ₀..τ, s / (s ^ 2 - s + A))) := by rfl

/-- Evaluation lemma for `isParamEta`. -/
@[simp, grind =]
theorem isParamEta_apply (A C τ₀ τ : ℝ) :
    isParamEta A C τ₀ τ = C * Real.exp (-(∫ s in τ₀..τ, s / (s ^ 2 - s + A))) := by rfl

/-- Repaired parametric ordinate `w(τ) = τ * isParamEta A C τ₀ τ`. -/
def isParamW (A C τ₀ τ : ℝ) : ℝ := τ * isParamEta A C τ₀ τ

/-- Defining equality for `isParamW`. -/
theorem isParamW_def (A C τ₀ : ℝ) :
    isParamW A C τ₀ = fun τ ↦ τ * isParamEta A C τ₀ τ := by rfl

/-- Evaluation lemma for `isParamW`. -/
@[simp, grind =]
theorem isParamW_apply (A C τ₀ τ : ℝ) : isParamW A C τ₀ τ = τ * isParamEta A C τ₀ τ := by rfl

/-- Nonvanishing of `isParamEta A C τ₀ τ` when `C ≠ 0`. -/
theorem isParamEta_ne_zero {A C τ₀ τ : ℝ} (hC : C ≠ 0) : isParamEta A C τ₀ τ ≠ 0 := by
  rw [isParamEta_apply]; exact mul_ne_zero hC (Real.exp_pos _).ne'

/-- Positivity of `isParamEta A C τ₀ τ` when `0 < C`. -/
theorem isParamEta_pos {A C τ₀ τ : ℝ} (hC : 0 < C) : 0 < isParamEta A C τ₀ τ := by
  rw [isParamEta_apply]; exact mul_pos hC (Real.exp_pos _)

/-- Abel equation in `(H, w)` coordinates derived from parametric factorization conditions. -/
theorem abelEq_israelStewart {α₁ α₂ α₃ H : ℝ} (h1 : 1 + α₁ ≠ 0) (hH : 0 < H)
    {φ₁ φ₂ : ℝ → ℝ} {φ₁' : ℝ}
    (hφ₁ : HasDerivAt φ₁ φ₁' H)
    (hc₁ : φ₁ H + φ₂ H + H / (α₁ + 1) * φ₁' = -(α₂ * H))
    (hc₂ : H / (α₁ + 1) * (φ₁ H * φ₂ H) = α₃ * H ^ 3) :
    ∃ w' : ℝ, HasDerivAt (abelTransform α₁ φ₁) w' H ∧
      abelTransform α₁ φ₁ H * w' =
        α₂ * H ^ (1 + α₁) * abelTransform α₁ φ₁ H - α₃ * H ^ (3 + 2 * α₁) := by
  have h1' : α₁ + 1 ≠ 0 := by rwa [add_comm]
  obtain ⟨w', hw', habel⟩ := abelEq_of_paramFactorConditions
    (F := fun h ↦ α₂ * h) (G := fun h ↦ α₃ * h ^ 3) h1' hH hφ₁ hc₁ hc₂
  refine ⟨w', hw', ?_⟩
  have hp1 : H * H ^ α₁ = H ^ (1 + α₁) := by
    rw [add_comm, Real.rpow_add hH, Real.rpow_one, mul_comm]
  have hp2 : H ^ 3 * H ^ (2 * α₁) = H ^ (3 + 2 * α₁) := by
    rw [← Real.rpow_natCast H 3, ← Real.rpow_add hH]; norm_num
  calc
    abelTransform α₁ φ₁ H * w'
      = α₂ * H * H ^ α₁ * abelTransform α₁ φ₁ H - α₃ * H ^ 3 * H ^ (2 * α₁) := habel
    _ = α₂ * (H * H ^ α₁) * abelTransform α₁ φ₁ H - α₃ * (H ^ 3 * H ^ (2 * α₁)) := by ring
    _ = α₂ * H ^ (1 + α₁) * abelTransform α₁ φ₁ H - α₃ * H ^ (3 + 2 * α₁) := by rw [hp1, hp2]

/-- Factored form of the Israel–Stewart Abel equation in `(H, w)` coordinates when `α₂ ≠ 0`. -/
theorem abelEq_israelStewart_factored {α₁ α₂ α₃ H : ℝ} (h1 : 1 + α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hH : 0 < H) {φ₁ φ₂ : ℝ → ℝ} {φ₁' : ℝ}
    (hφ₁ : HasDerivAt φ₁ φ₁' H)
    (hc₁ : φ₁ H + φ₂ H + H / (α₁ + 1) * φ₁' = -(α₂ * H))
    (hc₂ : H / (α₁ + 1) * (φ₁ H * φ₂ H) = α₃ * H ^ 3) :
    ∃ w' : ℝ, HasDerivAt (abelTransform α₁ φ₁) w' H ∧
      abelTransform α₁ φ₁ H * w' =
        α₂ * H ^ (1 + α₁) * (abelTransform α₁ φ₁ H - α₃ / α₂ * H ^ (2 + α₁)) := by
  obtain ⟨w', hw', habel⟩ := abelEq_israelStewart h1 hH hφ₁ hc₁ hc₂
  refine ⟨w', hw', ?_⟩
  rw [habel]
  have hp : H ^ (1 + α₁) * H ^ (2 + α₁) = H ^ (3 + 2 * α₁) := by
    rw [← Real.rpow_add hH]; ring_nf
  rw [← hp]
  field_simp [hα₂]

/-- Expression of `abelTransform α₁ (isPhi1 s α₁ α₂ α₃) H` in terms of `isEta α₁ α₂ H`. -/
theorem abelTransform_isPhi1 {s α₁ α₂ α₃ H : ℝ} (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) (hH : 0 < H) :
    abelTransform α₁ (isPhi1 s α₁ α₂ α₃) H =
      ((1 - s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) / α₂) / 2) * isEta α₁ α₂ H := by
  rw [abelTransform_apply, isPhi1_apply, isEta_apply]
  have h1' : α₁ + 1 ≠ 0 := by rwa [add_comm]
  have hp : H ^ (α₁ + 1) * H = H ^ (2 + α₁) := by
    calc
      H ^ (α₁ + 1) * H = H ^ (α₁ + 1) * H ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ (2 + α₁) := by rw [← Real.rpow_add hH]; ring_nf
  have hmul :
      -(H ^ (α₁ + 1) *
        ((1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) / (2 * (2 + α₁))) *
          H) / (α₁ + 1)) =
        -((1 + α₁) * ((-α₂ + s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁))) /
          (2 * (2 + α₁))) / (α₁ + 1)) * (H ^ (α₁ + 1) * H) := by ring
  rw [hmul, hp]
  field_simp [h1, h1', h2, hα₂]; ring

/-- When `0 < α₂`, `abelTransform α₁ (isPhi1 s α₁ α₂ α₃) H` simplifies to
`((1 - s * √(1 - 4 * A)) / 2) * isEta α₁ α₂ H`. -/
theorem abelTransform_isPhi1_of_pos {s α₁ α₂ α₃ H : ℝ} (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hα₂ : 0 < α₂) (hH : 0 < H) :
    abelTransform α₁ (isPhi1 s α₁ α₂ α₃) H =
      ((1 - s * Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) / 2) * isEta α₁ α₂ H := by
  rw [abelTransform_isPhi1 h1 h2 hα₂.ne' hH, isParamA_apply]
  have hsqrt :
      Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) / α₂ =
        Real.sqrt (1 - 4 * (α₃ * (2 + α₁) / α₂ ^ 2)) := by
    have hEq : 1 - 4 * (α₃ * (2 + α₁) / α₂ ^ 2) =
        (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) / α₂ ^ 2 := by
      field_simp [hα₂.ne']
    rw [hEq]
    by_cases hΔ : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁)
    · rw [Real.sqrt_div hΔ (α₂ ^ 2), Real.sqrt_sq hα₂.le]
    · have hle : α₂ ^ 2 - 4 * α₃ * (2 + α₁) ≤ 0 := le_of_not_ge hΔ
      have hdiv : (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) / α₂ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg α₂)
      rw [Real.sqrt_eq_zero_of_nonpos hle, Real.sqrt_eq_zero_of_nonpos hdiv, zero_div]
  rw [mul_div_assoc s, hsqrt]

/-- Canonical Abel coordinate transformation: `W ∘ isEta α₁ α₂` solves the `(H, w)` Abel ODE at
`H > 0` iff `W` solves `W * dW/dη = W - A * η` at `η = isEta α₁ α₂ H`. -/
theorem abelCanonical_iff_abelEq {α₁ α₂ α₃ H W' : ℝ} (hα₂ : α₂ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hH : 0 < H) {W : ℝ → ℝ} (hW : HasDerivAt W W' (isEta α₁ α₂ H)) :
    HasDerivAt (fun h ↦ W (isEta α₁ α₂ h)) (W' * (α₂ * H ^ (1 + α₁))) H ∧
      ((W (isEta α₁ α₂ H) * W' =
          W (isEta α₁ α₂ H) - isParamA α₁ α₂ α₃ * isEta α₁ α₂ H) ↔
        W (isEta α₁ α₂ H) * (W' * (α₂ * H ^ (1 + α₁))) =
          α₂ * H ^ (1 + α₁) * (W (isEta α₁ α₂ H) - α₃ / α₂ * H ^ (2 + α₁))) := by
  have heta : HasDerivAt (isEta α₁ α₂) (α₂ * H ^ (1 + α₁)) H := by
    rw [isEta_def]
    refine ((Real.hasDerivAt_rpow_const (p := 2 + α₁) (Or.inl hH.ne')).const_mul
      (α₂ / (2 + α₁))).congr_deriv ?_
    rw [show 2 + α₁ - 1 = 1 + α₁ by ring]
    field_simp [h2]
  refine ⟨hW.comp H heta, ?_⟩
  have hfac_ne : α₂ * H ^ (1 + α₁) ≠ 0 :=
    mul_ne_zero hα₂ (Real.rpow_pos_of_pos hH (1 + α₁)).ne'
  have hterm : isParamA α₁ α₂ α₃ * isEta α₁ α₂ H = α₃ / α₂ * H ^ (2 + α₁) := by
    rw [isParamA_apply, isEta_apply]
    field_simp [h2, hα₂]
  rw [hterm]
  exact ⟨fun hcanon ↦ by
      calc W (isEta α₁ α₂ H) * (W' * (α₂ * H ^ (1 + α₁)))
          = α₂ * H ^ (1 + α₁) * (W (isEta α₁ α₂ H) * W') := by ring
        _ = α₂ * H ^ (1 + α₁) * (W (isEta α₁ α₂ H) - α₃ / α₂ * H ^ (2 + α₁)) := by rw [hcanon],
    fun habel ↦ mul_left_cancel₀ hfac_ne (by linarith [habel])⟩

/-- Linear particular branch `W(η) = ((1 - s * √(1 - 4 * A)) / 2) * η` solves `W * dW/dη = W - A
* η` for `s^2 = 1` and `4 * A ≤ 1`. -/
theorem abelCanonical_particular {s A η : ℝ} (hs : s ^ 2 = 1) (hA : 4 * A ≤ 1) :
    let m : ℝ := (1 - s * Real.sqrt (1 - 4 * A)) / 2
    HasDerivAt (fun y ↦ m * y) m η ∧ (m * η) * m = m * η - A * η := by
  intro m
  refine ⟨by simpa using (hasDerivAt_id η).const_mul m, ?_⟩
  have hsq : Real.sqrt (1 - 4 * A) ^ 2 = 1 - 4 * A := Real.sq_sqrt (by linarith)
  have hid : (m * η) * m - (m * η - A * η) =
      η / 4 * (s ^ 2 * Real.sqrt (1 - 4 * A) ^ 2 - (1 - 4 * A)) := by
    dsimp [m]; ring
  rw [hs, one_mul, hsq, sub_self, mul_zero] at hid
  linarith

/-- General derivative lemma for `τ ↦ C * exp(-∫ τ₀..τ, s / (s^2 - s + k))` on any convex open
interval avoiding zeros of `s^2 - s + k`. -/
private lemma hasDerivAt_polyParamPair {k C τ₀ τ : ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hτ₀ : τ₀ ∈ U) (hτ : τ ∈ U)
    (hU_ne : ∀ s ∈ U, s ^ 2 - s + k ≠ 0) :
    let eta : ℝ → ℝ := fun u ↦ C * Real.exp (-(∫ s in τ₀..u, s / (s ^ 2 - s + k)))
    let w : ℝ → ℝ := fun u ↦ u * eta u
    HasDerivAt eta (-(τ / (τ ^ 2 - τ + k)) * eta τ) τ ∧
      HasDerivAt w (((-τ + k) / (τ ^ 2 - τ + k)) * eta τ) τ := by
  intro eta w
  let f : ℝ → ℝ := fun s ↦ s / (s ^ 2 - s + k)
  have hf_cont : ContinuousOn f U :=
    continuousOn_id.div ((continuousOn_pow 2).sub continuousOn_id |>.add continuousOn_const)
      hU_ne
  have hf_int : IntervalIntegrable f MeasureTheory.volume τ₀ τ :=
    (hf_cont.mono (hU_conv.ordConnected.uIcc_subset hτ₀ hτ)).intervalIntegrable
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 τ) MeasureTheory.volume :=
    hf_cont.stronglyMeasurableAtFilter hU_open τ hτ
  have hint : HasDerivAt (fun u ↦ ∫ s in τ₀..u, f s) (f τ) τ :=
    intervalIntegral.integral_hasDerivAt_right hf_int hf_meas
      (hf_cont.continuousAt (hU_open.mem_nhds hτ))
  have heta : HasDerivAt eta (-(τ / (τ ^ 2 - τ + k)) * eta τ) τ :=
    ((hint.neg.exp).const_mul C).congr_deriv (by dsimp [eta, f]; ring)
  have hw : HasDerivAt w (((-τ + k) / (τ ^ 2 - τ + k)) * eta τ) τ := by
    have hden : τ ^ 2 - τ + k ≠ 0 := hU_ne τ hτ
    have heq : (-τ + k) / (τ ^ 2 - τ + k) = 1 - τ ^ 2 / (τ ^ 2 - τ + k) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden]
      ring
    refine ((hasDerivAt_id τ).mul heta).congr_deriv ?_
    dsimp [w]
    rw [heq]
    ring
  exact ⟨heta, hw⟩

/-- Repaired parametric Abel solution `(isParamEta, isParamW)` satisfies `w * w' = (w - A * η) *
η'` on any convex open interval avoiding zeros of `s^2 - s + A`. -/
theorem isParam_abel_ode {A C τ₀ τ : ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hτ₀ : τ₀ ∈ U) (hτ : τ ∈ U)
    (hU_ne : ∀ s ∈ U, s ^ 2 - s + A ≠ 0) :
    let η' : ℝ := -(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    let w' : ℝ := ((-τ + A) / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    HasDerivAt (isParamEta A C τ₀) η' τ ∧
      HasDerivAt (isParamW A C τ₀) w' τ ∧
      isParamW A C τ₀ τ * w' = (isParamW A C τ₀ τ - A * isParamEta A C τ₀ τ) * η' := by
  intro η' w'
  obtain ⟨heta, hw⟩ := hasDerivAt_polyParamPair hU_open hU_conv hτ₀ hτ hU_ne
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [η']; rw [isParamEta_def]; exact heta
  · dsimp only [w']; rw [isParamW_def, isParamEta_def]; exact hw
  · rw [isParamW_apply]; dsimp only [η', w']; ring

/-- Any function `W` agreeing locally with `isParamW ∘ (isParamEta)⁻¹` around `τ` (`C ≠ 0`,
`τ ≠ 0`) solves `W * dW/dη = W - A * η`. -/
theorem isParam_abel_sol_of_comp {A C τ₀ τ W' : ℝ} {U : Set ℝ} {W : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hτ₀ : τ₀ ∈ U) (hτ : τ ∈ U)
    (hU_ne : ∀ s ∈ U, s ^ 2 - s + A ≠ 0) (hC : C ≠ 0) (hτ_ne : τ ≠ 0)
    (hW : HasDerivAt W W' (isParamEta A C τ₀ τ))
    (hcomp : (fun u ↦ W (isParamEta A C τ₀ u)) =ᶠ[𝓝 τ] isParamW A C τ₀) :
    W (isParamEta A C τ₀ τ) * W' = W (isParamEta A C τ₀ τ) - A * isParamEta A C τ₀ τ := by
  obtain ⟨heta, hw, hode⟩ := isParam_abel_ode (C := C) hU_open hU_conv hτ₀ hτ hU_ne
  have hw'_eq : W' * (-(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ) =
      ((-τ + A) / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ :=
    ((hW.comp τ heta).congr_of_eventuallyEq hcomp.symm).unique hw
  have heta'_ne : -(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hτ_ne (hU_ne τ hτ))) (isParamEta_ne_zero hC)
  rw [hcomp.eq_of_nhds]
  refine mul_right_cancel₀ heta'_ne ?_
  calc
    (isParamW A C τ₀ τ * W') * (-(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ)
      = isParamW A C τ₀ τ * (W' * (-(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ)) := by ring
    _ = isParamW A C τ₀ τ * (((-τ + A) / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ) := by
        rw [hw'_eq]
    _ = (isParamW A C τ₀ τ - A * isParamEta A C τ₀ τ) *
          (-(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ) := hode

private lemma quadPoly_ne_zero_of_Ioo {A s : ℝ} (hA : 4 * A < 1)
    (hs : s ∈ Ioo ((1 - Real.sqrt (1 - 4 * A)) / 2) ((1 + Real.sqrt (1 - 4 * A)) / 2)) :
    s ^ 2 - s + A ≠ 0 := by
  have hsq : Real.sqrt (1 - 4 * A) ^ 2 = 1 - 4 * A := Real.sq_sqrt (by linarith)
  have hlt1 : s - 1 / 2 < Real.sqrt (1 - 4 * A) / 2 := by linarith [hs.2]
  have hlt2 : -(Real.sqrt (1 - 4 * A) / 2) < s - 1 / 2 := by linarith [hs.1]
  have habs : (s - 1 / 2) ^ 2 < (Real.sqrt (1 - 4 * A) / 2) ^ 2 := by nlinarith
  nlinarith

private lemma quadPoly_ne_zero_of_Ioi {A s : ℝ} (hA : 4 * A < 1)
    (hs : s ∈ Ioi ((1 + Real.sqrt (1 - 4 * A)) / 2)) :
    s ^ 2 - s + A ≠ 0 := by
  have hsq : Real.sqrt (1 - 4 * A) ^ 2 = 1 - 4 * A := Real.sq_sqrt (by linarith)
  have hgt : Real.sqrt (1 - 4 * A) / 2 < s - 1 / 2 := by linarith [hs.out]
  have hpos : 0 ≤ Real.sqrt (1 - 4 * A) / 2 := by positivity
  nlinarith

/-- For `1 < 4 * A`, the repaired parametric solution satisfies the parametric Abel ODE globally
on `ℝ`. -/
theorem isParam_abel_ode_of_gt {A C τ₀ τ : ℝ} (hA : 1 < 4 * A) :
    let η' := -(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    let w' := ((-τ + A) / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    HasDerivAt (isParamEta A C τ₀) η' τ ∧ HasDerivAt (isParamW A C τ₀) w' τ ∧
      isParamW A C τ₀ τ * w' = (isParamW A C τ₀ τ - A * isParamEta A C τ₀ τ) * η' :=
  isParam_abel_ode isOpen_univ convex_univ (mem_univ τ₀) (mem_univ τ)
    fun s _ ↦ by nlinarith [sq_nonneg (s - 1 / 2)]

/-- For `4 * A < 1`, the repaired parametric solution satisfies the parametric Abel ODE on `((1 -
√(1 - 4 * A)) / 2, (1 + √(1 - 4 * A)) / 2)`. -/
theorem isParam_abel_ode_Ioo {A C τ₀ τ : ℝ} (hA : 4 * A < 1)
    (hτ₀ : τ₀ ∈ Ioo ((1 - Real.sqrt (1 - 4 * A)) / 2) ((1 + Real.sqrt (1 - 4 * A)) / 2))
    (hτ : τ ∈ Ioo ((1 - Real.sqrt (1 - 4 * A)) / 2) ((1 + Real.sqrt (1 - 4 * A)) / 2)) :
    let η' := -(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    let w' := ((-τ + A) / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    HasDerivAt (isParamEta A C τ₀) η' τ ∧ HasDerivAt (isParamW A C τ₀) w' τ ∧
      isParamW A C τ₀ τ * w' = (isParamW A C τ₀ τ - A * isParamEta A C τ₀ τ) * η' :=
  isParam_abel_ode isOpen_Ioo (convex_Ioo _ _) hτ₀ hτ fun _ hs ↦ quadPoly_ne_zero_of_Ioo hA hs

/-- For `4 * A < 1`, the repaired parametric solution satisfies the parametric Abel ODE on `((1 +
√(1 - 4 * A)) / 2, ∞)`. -/
theorem isParam_abel_ode_Ioi {A C τ₀ τ : ℝ} (hA : 4 * A < 1)
    (hτ₀ : τ₀ ∈ Ioi ((1 + Real.sqrt (1 - 4 * A)) / 2))
    (hτ : τ ∈ Ioi ((1 + Real.sqrt (1 - 4 * A)) / 2)) :
    let η' := -(τ / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    let w' := ((-τ + A) / (τ ^ 2 - τ + A)) * isParamEta A C τ₀ τ
    HasDerivAt (isParamEta A C τ₀) η' τ ∧ HasDerivAt (isParamW A C τ₀) w' τ ∧
      isParamW A C τ₀ τ * w' = (isParamW A C τ₀ τ - A * isParamEta A C τ₀ τ) * η' :=
  isParam_abel_ode isOpen_Ioi (convex_Ioi _) hτ₀ hτ fun _ hs ↦ quadPoly_ne_zero_of_Ioi hA hs

end AbelAndParametric

/-! ### 5. Dynamic Equation, Physical Witnesses, and Section 4 Errata Counterexamples -/

section DynamicWitnessAndErrata

/-- Dynamic equation `d/dt (H^(1 + α₁)) = -(1 + α₁) * abelTransform α₁ φ₁ (H t)` for any
first-order factor solution. -/
theorem isDynamicEq_of_paramFirstOrder {α₁ : ℝ} (h1 : 1 + α₁ ≠ 0) {φ₁ H : ℝ → ℝ}
    {S : Set ℝ} (hfirst : IsFirstOrderFactorSolOn H φ₁ (fun t ↦ (H t) ^ (1 + α₁)) S) :
    ∀ t ∈ S, HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁))
      (-(1 + α₁) * abelTransform α₁ φ₁ (H t)) S t := by
  rcases (isFirstOrderFactorSolOn_iff).mp hfirst with ⟨z', hz⟩
  intro t ht
  refine (hz t ht).1.congr_deriv ?_
  rw [sub_eq_zero.mp (hz t ht).2, abelTransform_apply, add_comm α₁ 1]
  field_simp [h1]

/-- Repaired dynamic equation including the `1 / 2` factor in terms of `α₁, α₂, α₃`. -/
theorem isDynamicEq_repaired {s α₁ α₂ α₃ : ℝ} (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) {H : ℝ → ℝ} {S : Set ℝ} (hxpos : ∀ t ∈ S, 0 < H t)
    (hfirst : IsFirstOrderFactorSolOn H (isPhi1 s α₁ α₂ α₃) (fun t ↦ (H t) ^ (1 + α₁)) S) :
    ∀ t ∈ S, HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁))
      (-((1 + α₁) / 2) * (1 - s * Real.sqrt (α₂ ^ 2 - 4 * α₃ * (2 + α₁)) / α₂) *
        isEta α₁ α₂ (H t)) S t := by
  intro t ht
  have hd := isDynamicEq_of_paramFirstOrder h1 hfirst t ht
  rw [abelTransform_isPhi1 h1 h2 hα₂ (hxpos t ht)] at hd
  exact hd.congr_deriv (by ring)

/-- Repaired dynamic equation in terms of `isParamA α₁ α₂ α₃` whenever `0 < α₂`. -/
theorem isDynamicEq_repaired_of_pos {s α₁ α₂ α₃ : ℝ} (h1 : 1 + α₁ ≠ 0) (h2 : 2 + α₁ ≠ 0)
    (hα₂ : 0 < α₂) {H : ℝ → ℝ} {S : Set ℝ} (hxpos : ∀ t ∈ S, 0 < H t)
    (hfirst : IsFirstOrderFactorSolOn H (isPhi1 s α₁ α₂ α₃) (fun t ↦ (H t) ^ (1 + α₁)) S) :
    ∀ t ∈ S, HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁))
      (-((1 + α₁) / 2) * (1 - s * Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) *
        isEta α₁ α₂ (H t)) S t := by
  intro t ht
  have hd := isDynamicEq_of_paramFirstOrder h1 hfirst t ht
  rw [abelTransform_isPhi1_of_pos h1 h2 hα₂ (hxpos t ht)] at hd
  exact hd.congr_deriv (by ring)

/-- Concrete physical witness for the `ε = 3 / 4, ξ₀ = 3 / 4, ω = 1 / 2` regime: all hypotheses
of the factorization, explicit Hubble solution, and repaired dynamic equation hold jointly. -/
theorem fig3_witness_params :
    let ω : ℝ := 1 / 2
    let ε : ℝ := 3 / 4
    let ξ₀ : ℝ := 3 / 4
    let α₁ := isAlpha1 ω
    let α₂ := isAlpha2 ω ε ξ₀
    let α₃ := isAlpha3 ω ε ξ₀
    let H := isHubbleSol (-(cruzRoot 1 α₁ α₂ α₃ * α₃)⁻¹) 0 1
    let S := {t | 0 < H t}
    0 ≤ ω ∧ ω < 1 ∧ 0 < isDelta ω ∧
      α₁ = -(4 / 3) ∧ α₂ = 3 + 3 * Real.sqrt 3 / 4 ∧
      α₃ = 27 / 32 + 27 * Real.sqrt 3 / 16 ∧
      1 + α₁ ≠ 0 ∧ 0 < 2 + α₁ ∧ 0 < α₂ ∧ α₃ ≠ 0 ∧
      α₂ ^ 2 - 4 * α₃ * (2 + α₁) = 135 / 16 ∧
      0 < isParamA α₁ α₂ α₃ ∧ isParamA α₁ α₂ α₃ < 1 / 4 ∧
      IsOpen S ∧ (0 : ℝ) ∈ S ∧ H 0 = 1 ∧
      IsFirstOrderFactorSolOn H (isPhi1 1 α₁ α₂ α₃) (fun t ↦ (H t) ^ (1 + α₁)) S ∧
      IsSecondOrderFactorSolOn H (isPhi1 1 α₁ α₂ α₃) (isPhi2 1 α₁ α₂ α₃)
        (fun t ↦ (H t) ^ (1 + α₁)) S ∧
      IsIsraelStewartSolOn α₁ α₂ α₃ S H ∧
      (∀ t ∈ S, HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁))
        (-((1 + α₁) / 2) * (1 - Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) *
          isEta α₁ α₂ (H t)) S t) := by
  intro ω ε ξ₀ α₁ α₂ α₃ H S
  let a₁ := cruzRoot 1 α₁ α₂ α₃
  have hω₀ : (0 : ℝ) ≤ ω := by norm_num [ω]
  have hω₁ : ω < 1 := by norm_num [ω]
  have hα₁ : α₁ = -(4 / 3) := by dsimp [α₁]; rw [isAlpha1_eq hω₀]; norm_num [ω]
  have hα₂ : α₂ = 3 + 3 * Real.sqrt 3 / 4 := by
    dsimp [α₂]; rw [isAlpha2_eq hω₀]; norm_num [ω, ε, ξ₀]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hα₃ : α₃ = 27 / 32 + 27 * Real.sqrt 3 / 16 := by
    dsimp [α₃, isAlpha3, ω, ε, ξ₀]; field_simp [hpos3.ne']; nlinarith [hsq3]
  have h1 : 1 + α₁ ≠ 0 := by rw [hα₁]; norm_num
  have h2_pos : 0 < 2 + α₁ := by rw [hα₁]; norm_num
  have hα₂_pos : 0 < α₂ := by rw [hα₂]; positivity
  have hα₃_pos : 0 < α₃ := by rw [hα₃]; positivity
  have hα₃_ne : α₃ ≠ 0 := hα₃_pos.ne'
  have hΔ : α₂ ^ 2 - 4 * α₃ * (2 + α₁) = 135 / 16 := by rw [hα₁, hα₂, hα₃]; nlinarith [hsq3]
  have hΔ_nonneg : 0 ≤ α₂ ^ 2 - 4 * α₃ * (2 + α₁) := by linarith [hΔ]
  have hA_lt : isParamA α₁ α₂ α₃ < 1 / 4 := by
    rw [isParamA_apply, div_lt_iff₀ (sq_pos_of_pos hα₂_pos)]; linarith [hΔ]
  have ha₁ : a₁ ≠ 0 := cruzRoot_ne_zero (one_pow 2) hα₃_ne h2_pos.ne' hΔ_nonneg
  have hA_hub : -(a₁ * α₃)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero ha₁ hα₃_ne))
  have h1st := isHubbleSol_firstOrder (t₀ := 0) (H₀ := 1) h1 h2_pos.ne' (one_pow 2) hα₃_ne
    hΔ_nonneg
  have hdyn := isDynamicEq_repaired_of_pos h1 h2_pos.ne' hα₂_pos (fun _ ht ↦ ht) h1st
  refine ⟨hω₀, hω₁, isDelta_pos hω₀, hα₁, hα₂, hα₃, h1, h2_pos, hα₂_pos, hα₃_ne, hΔ,
    by rw [isParamA_apply]; positivity, hA_lt, isOpen_isHubbleSol_pos _ 0 1,
    t0_mem_isHubbleSol_pos hA_hub one_pos, isHubbleSol_at_t0 hA_hub one_ne_zero, h1st,
    isHubbleSol_secondOrder (t₀ := 0) (H₀ := 1) h1 h2_pos.ne' (one_pow 2) hα₃_ne hΔ_nonneg,
    isHubbleSol_isIsraelStewart (t₀ := 0) (H₀ := 1) h2_pos.ne' (one_pow 2) hα₃_ne hΔ_nonneg,
    fun t ht ↦ ?_⟩
  simpa only [one_mul] using hdyn t ht

/-- Explicit rational-coefficient cosmological witness achieving `A = 1 / 5` at `ω = 1 / 2,
ε = 1 / 5, ξ₀ = √3 / 10`. -/
theorem fig4_rational_witness :
    let ω : ℝ := 1 / 2
    let ε : ℝ := 1 / 5
    let ξ₀ : ℝ := Real.sqrt 3 / 10
    let α₁ := isAlpha1 ω
    let α₂ := isAlpha2 ω ε ξ₀
    let α₃ := isAlpha3 ω ε ξ₀
    let a₁ := cruzRoot 1 α₁ α₂ α₃
    let H := isHubbleSol (-(a₁ * α₃)⁻¹) 0 1
    let S := {t | 0 < H t}
    0 ≤ ω ∧ ω < 1 ∧ α₁ = -(4 / 3) ∧ α₂ = 9 / 2 ∧ α₃ = 243 / 40 ∧
      isParamA α₁ α₂ α₃ = 1 / 5 ∧ 0 < α₂ ^ 2 - 4 * α₃ * (2 + α₁) ∧
      IsIsraelStewartSolOn α₁ α₂ α₃ S H ∧
      (∀ t ∈ S, HasDerivWithinAt (fun u ↦ (H u) ^ (1 + α₁))
        (-((1 + α₁) / 2) * (1 - Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) *
          isEta α₁ α₂ (H t)) S t) ∧
      (let A := isParamA α₁ α₂ α₃
       let η' := -((3 / 5) / ((3 / 5) ^ 2 - (3 / 5) + A)) * isParamEta A 1 (1 / 2) (3 / 5)
       let w' := ((-(3 / 5) + A) / ((3 / 5) ^ 2 - (3 / 5) + A)) * isParamEta A 1 (1 / 2) (3 / 5)
       HasDerivAt (isParamEta A 1 (1 / 2)) η' (3 / 5) ∧
         HasDerivAt (isParamW A 1 (1 / 2)) w' (3 / 5) ∧
         isParamW A 1 (1 / 2) (3 / 5) * w' =
           (isParamW A 1 (1 / 2) (3 / 5) - A * isParamEta A 1 (1 / 2) (3 / 5)) * η') := by
  intro ω ε ξ₀ α₁ α₂ α₃ a₁ H S
  have hω₀ : (0 : ℝ) ≤ ω := by norm_num [ω]
  have hα₁ : α₁ = -(4 / 3) := by dsimp [α₁]; rw [isAlpha1_eq hω₀]; norm_num [ω]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hα₂ : α₂ = 9 / 2 := by
    dsimp [α₂]; rw [isAlpha2_eq hω₀]; dsimp [ω, ε, ξ₀]; field_simp [hpos3.ne']; nlinarith [hsq3]
  have hα₃ : α₃ = 243 / 40 := by
    dsimp [α₃, isAlpha3, ω, ε, ξ₀]; field_simp [hpos3.ne']; nlinarith [hsq3]
  have hA : isParamA α₁ α₂ α₃ = 1 / 5 := by rw [isParamA_apply, hα₁, hα₂, hα₃]; norm_num
  have hΔ : 0 < α₂ ^ 2 - 4 * α₃ * (2 + α₁) := by rw [hα₁, hα₂, hα₃]; norm_num
  have h1 : 1 + α₁ ≠ 0 := by rw [hα₁]; norm_num
  have h2 : 2 + α₁ ≠ 0 := by rw [hα₁]; norm_num
  have hα₂_pos : 0 < α₂ := by rw [hα₂]; norm_num
  have hα₃_ne : α₃ ≠ 0 := by rw [hα₃]; norm_num
  have h1st := isHubbleSol_firstOrder (t₀ := 0) (H₀ := 1) h1 h2 (one_pow 2) hα₃_ne hΔ.le
  have hdyn := isDynamicEq_repaired_of_pos h1 h2 hα₂_pos (fun _ ht ↦ ht) h1st
  have habel : ∀ A, A = 1 / 5 →
      (let η' := -((3 / 5) / ((3 / 5) ^ 2 - (3 / 5) + A)) * isParamEta A 1 (1 / 2) (3 / 5)
       let w' := ((-(3 / 5) + A) / ((3 / 5) ^ 2 - (3 / 5) + A)) * isParamEta A 1 (1 / 2) (3 / 5)
       HasDerivAt (isParamEta A 1 (1 / 2)) η' (3 / 5) ∧
         HasDerivAt (isParamW A 1 (1 / 2)) w' (3 / 5) ∧
         isParamW A 1 (1 / 2) (3 / 5) * w' =
           (isParamW A 1 (1 / 2) (3 / 5) - A * isParamEta A 1 (1 / 2) (3 / 5)) * η') := by
    rintro A rfl
    have hr_lo : (1 - Real.sqrt (1 - 4 * (1 / 5 : ℝ))) / 2 < 1 / 2 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 - 4 * (1 / 5))]
    have hr_hi : (3 / 5 : ℝ) < (1 + Real.sqrt (1 - 4 * (1 / 5 : ℝ))) / 2 := by
      have hs : (1 / 5 : ℝ) < Real.sqrt (1 - 4 * (1 / 5 : ℝ)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    exact isParam_abel_ode_Ioo (by norm_num) ⟨hr_lo, by linarith⟩ ⟨by linarith, hr_hi⟩
  exact ⟨hω₀, by norm_num [ω], hα₁, hα₂, hα₃, hA, hΔ,
    isHubbleSol_isIsraelStewart (t₀ := 0) (H₀ := 1) h2 (one_pow 2) hα₃_ne hΔ.le,
    fun t ht ↦ by simpa only [one_mul] using hdyn t ht, habel _ hA⟩

/-- Existence by the intermediate value theorem of `ω ∈ (4 / 5, 9 / 10)` realizing `isParamA = 1 /
5` at `ε = 3 / 4, ξ₀ = 3 / 4`. -/
theorem exists_fig4_omega :
    ∃ ω ∈ Ioo (4 / 5 : ℝ) (9 / 10),
      let α₁ := isAlpha1 ω
      let α₂ := isAlpha2 ω (3 / 4) (3 / 4)
      let α₃ := isAlpha3 ω (3 / 4) (3 / 4)
      isParamA α₁ α₂ α₃ = 1 / 5 ∧ 0 ≤ ω ∧ ω < 1 ∧ 1 + α₁ ≠ 0 ∧ 0 < 2 + α₁ ∧
        0 < α₂ ∧ α₃ ≠ 0 ∧ 0 < α₂ ^ 2 - 4 * α₃ * (2 + α₁) := by
  let g : ℝ → ℝ := fun ω ↦
    isParamA (isAlpha1 ω) (isAlpha2 ω (3 / 4) (3 / 4)) (isAlpha3 ω (3 / 4) (3 / 4))
  have hg_cont : ContinuousOn g (Icc (4 / 5) (9 / 10)) := by
    have hδ_ne : ∀ ω ∈ Icc (4 / 5 : ℝ) (9 / 10), isDelta ω ≠ 0 :=
      fun ω hω ↦ (isDelta_pos (by linarith [hω.1])).ne'
    have h1_ne : ∀ ω ∈ Icc (4 / 5 : ℝ) (9 / 10), (1 / 2 + ω) ≠ 0 :=
      fun ω hω ↦ by linarith [hω.1]
    have hα₂_ne : ∀ ω ∈ Icc (4 / 5 : ℝ) (9 / 10), isAlpha2 ω (3 / 4) (3 / 4) ≠ 0 :=
      fun ω hω ↦ (isAlpha2_pos (by linarith [hω.1]) (by linarith [hω.2]) (by norm_num)
        (by norm_num)).ne'
    have hc_δ : ContinuousOn isDelta (Icc (4 / 5) (9 / 10)) := by
      simp only [isDelta_def]
      exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).div
        (continuousOn_const.add continuousOn_id) h1_ne)
    have hc_α₁ : ContinuousOn isAlpha1 (Icc (4 / 5) (9 / 10)) := by
      simp only [isAlpha1_def]
      exact (continuousOn_const.div (continuousOn_const.mul hc_δ)
        (fun ω hω ↦ mul_ne_zero two_ne_zero (hδ_ne ω hω))).neg
    have hc_α₂ : ContinuousOn (fun ω ↦ isAlpha2 ω (3 / 4) (3 / 4)) (Icc (4 / 5) (9 / 10)) := by
      simp only [isAlpha2_def]
      exact ((continuousOn_const.add (continuousOn_const.mul
          (continuousOn_const.add continuousOn_id))).sub
        ((continuousOn_const.div (continuousOn_const.mul hc_δ)
          (fun ω hω ↦ mul_ne_zero (by norm_num) (hδ_ne ω hω))).mul
          (continuousOn_const.add continuousOn_id))).add
        ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))).div_const _)
    have hc_α₃ : ContinuousOn (fun ω ↦ isAlpha3 ω (3 / 4) (3 / 4)) (Icc (4 / 5) (9 / 10)) := by
      simp only [isAlpha3_def]
      exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).add
        ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))).mul
          (((continuousOn_const.add continuousOn_id).div_const _).sub continuousOn_const))
    dsimp [g]; simp only [isParamA_def]
    exact (hc_α₃.mul (continuousOn_const.add hc_α₁)).div (hc_α₂.pow 2)
      (fun ω hω ↦ pow_ne_zero 2 (hα₂_ne ω hω))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : g (4 / 5) < 1 / 5 := by
    dsimp [g]
    rw [isParamA_apply, div_lt_iff₀ (sq_pos_of_pos
      (isAlpha2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)))]
    have hΔ := isDiscr_isAlpha_eq (ω := 4 / 5) (ε := 3 / 4) (ξ₀ := 3 / 4)
      (by norm_num) (by norm_num)
    have hα₂ : isAlpha2 (4 / 5) (3 / 4) (3 / 4) = 3 + Real.sqrt 3 * (9 / 25) := by
      rw [isAlpha2_eq (by norm_num)]; ring
    have hlt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [hΔ, hα₂, hlt, hsq3]
  have hhi : 1 / 5 < g (9 / 10) := by
    dsimp [g]
    rw [isParamA_apply, lt_div_iff₀ (sq_pos_of_pos
      (isAlpha2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)))]
    have hΔ := isDiscr_isAlpha_eq (ω := 9 / 10) (ε := 3 / 4) (ξ₀ := 3 / 4)
      (by norm_num) (by norm_num)
    have hα₂ : isAlpha2 (9 / 10) (3 / 4) (3 / 4) = 3 + Real.sqrt 3 * (19 / 100) := by
      rw [isAlpha2_eq (by norm_num)]; ring
    have hgt : 5 / 3 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [hΔ, hα₂, hgt, hsq3]
  rcases intermediate_value_Ioo (by norm_num : (4 / 5 : ℝ) ≤ 9 / 10) hg_cont ⟨hlo, hhi⟩ with
    ⟨ω, hω, hA⟩
  refine ⟨ω, hω, hA, by linarith [hω.1], by linarith [hω.2],
    (one_add_isAlpha1_ne_zero_iff (by linarith [hω.1])).mpr (by linarith [hω.1]),
    two_add_isAlpha1_pos (by linarith [hω.1]),
    isAlpha2_pos (by linarith [hω.1]) (by linarith [hω.2]) (by norm_num) (by norm_num), ?_,
    isDiscr_isAlpha_pos (by linarith [hω.1]) (by linarith [hω.2]) (by norm_num) (by norm_num)⟩
  intro h3
  have hA0 : g ω = 0 := by dsimp [g]; rw [isParamA_apply, h3]; ring
  linarith [hA, hA0]

/-- Literal parametric coordinate using the printed denominator `s^2 - s - A`. -/
def literalIsraelParamEta (A C τ₀ τ : ℝ) : ℝ :=
  C * Real.exp (-(∫ s in τ₀..τ, s / (s ^ 2 - s - A)))

/-- Defining equality for `literalIsraelParamEta`. -/
theorem literalIsraelParamEta_def (A C τ₀ : ℝ) :
    literalIsraelParamEta A C τ₀ =
      fun τ ↦ C * Real.exp (-(∫ s in τ₀..τ, s / (s ^ 2 - s - A))) := by rfl

/-- Evaluation lemma for `literalIsraelParamEta`. -/
@[simp, grind =]
theorem literalIsraelParamEta_apply (A C τ₀ τ : ℝ) :
    literalIsraelParamEta A C τ₀ τ =
      C * Real.exp (-(∫ s in τ₀..τ, s / (s ^ 2 - s - A))) := by rfl

/-- Literal parametric ordinate `τ * literalIsraelParamEta A C τ₀ τ`. -/
def literalIsraelParamW (A C τ₀ τ : ℝ) : ℝ := τ * literalIsraelParamEta A C τ₀ τ

/-- Defining equality for `literalIsraelParamW`. -/
theorem literalIsraelParamW_def (A C τ₀ : ℝ) :
    literalIsraelParamW A C τ₀ = fun τ ↦ τ * literalIsraelParamEta A C τ₀ τ := by rfl

/-- Evaluation lemma for `literalIsraelParamW`. -/
@[simp, grind =]
theorem literalIsraelParamW_apply (A C τ₀ τ : ℝ) :
    literalIsraelParamW A C τ₀ τ = τ * literalIsraelParamEta A C τ₀ τ := by rfl

/-- Erratum counterexample for the parametric Abel formula: at `A = 1 / 5, C = 1, τ₀ = 2, τ = 3`,
the literal formula satisfies `W * w' = (W + A * η) * η'` and violates `W * w' = (W - A * η) *
η'`, whereas `isParamEta`/`isParamW` satisfy `W * w' = (W - A * η) * η'`. -/
theorem erratum_eq32_counterexample :
    (∃ η' w' : ℝ,
      HasDerivAt (literalIsraelParamEta (1 / 5) 1 2) η' 3 ∧
      HasDerivAt (literalIsraelParamW (1 / 5) 1 2) w' 3 ∧
      literalIsraelParamW (1 / 5) 1 2 3 * w' =
        (literalIsraelParamW (1 / 5) 1 2 3 +
          (1 / 5) * literalIsraelParamEta (1 / 5) 1 2 3) * η' ∧
      literalIsraelParamW (1 / 5) 1 2 3 * w' ≠
        (literalIsraelParamW (1 / 5) 1 2 3 -
          (1 / 5) * literalIsraelParamEta (1 / 5) 1 2 3) * η') ∧
    (∃ ηr' wr' : ℝ,
      HasDerivAt (isParamEta (1 / 5) 1 2) ηr' 3 ∧
      HasDerivAt (isParamW (1 / 5) 1 2) wr' 3 ∧
      isParamW (1 / 5) 1 2 3 * wr' =
        (isParamW (1 / 5) 1 2 3 - (1 / 5) * isParamEta (1 / 5) 1 2 3) * ηr') := by
  constructor
  · obtain ⟨heta, hw⟩ := hasDerivAt_polyParamPair (k := -(1 / 5)) (C := 1) (τ₀ := 2) (τ := 3)
      (isOpen_Ioi (a := (3 / 2 : ℝ))) (convex_Ioi _) (by norm_num) (by norm_num)
      (fun s hs ↦ by have hs' : 3 / 2 < s := hs; nlinarith)
    have heta' : HasDerivAt (literalIsraelParamEta (1 / 5) 1 2)
        (-(3 / (3 ^ 2 - 3 - 1 / 5)) * literalIsraelParamEta (1 / 5) 1 2 3) 3 := by
      simpa only [literalIsraelParamEta_def, sub_eq_add_neg] using heta
    have hw' : HasDerivAt (literalIsraelParamW (1 / 5) 1 2)
        (((-3 + -(1 / 5)) / (3 ^ 2 - 3 - 1 / 5)) * literalIsraelParamEta (1 / 5) 1 2 3) 3 := by
      simpa only [literalIsraelParamW_def, literalIsraelParamEta_def, sub_eq_add_neg] using hw
    refine ⟨_, _, heta', hw', by rw [literalIsraelParamW_apply]; ring, ?_⟩
    rw [literalIsraelParamW_apply]
    have hpos : 0 < literalIsraelParamEta (1 / 5) 1 2 3 := by
      rw [literalIsraelParamEta_apply]; positivity
    intro heq
    have hdiff : ((3 * literalIsraelParamEta (1 / 5) 1 2 3) *
        (((-3 + -(1 / 5)) / (3 ^ 2 - 3 - 1 / 5)) * literalIsraelParamEta (1 / 5) 1 2 3)) -
        ((3 * literalIsraelParamEta (1 / 5) 1 2 3 -
          1 / 5 * literalIsraelParamEta (1 / 5) 1 2 3) *
          (-(3 / (3 ^ 2 - 3 - 1 / 5)) * literalIsraelParamEta (1 / 5) 1 2 3)) =
        -(6 / 29) * literalIsraelParamEta (1 / 5) 1 2 3 ^ 2 := by ring
    have hz : -(6 / 29) * literalIsraelParamEta (1 / 5) 1 2 3 ^ 2 = 0 := by linarith
    nlinarith [sq_pos_of_pos hpos]
  · obtain ⟨heta, hw, hode⟩ := isParam_abel_ode (A := 1 / 5) (C := 1) (τ₀ := 2) (τ := 3)
      (isOpen_Ioi (a := (3 / 2 : ℝ))) (convex_Ioi _) (by norm_num) (by norm_num)
      fun s hs ↦ by have hs' : 3 / 2 < s := hs; nlinarith
    exact ⟨_, _, heta, hw, hode⟩

/-- Erratum counterexample for the dynamic equation: on the rational `A = 1 / 5` Hubble solution,
`d/dt (H^(1 + α₁))` at `t = 0` matches the `1 / 2`-repaired formula and disagrees with the literal
formula without `1 / 2` for both sign choices `σ = ±1`. -/
theorem erratum_eq35_counterexample :
    let α₁ := isAlpha1 (1 / 2)
    let α₂ := isAlpha2 (1 / 2) (1 / 5) (Real.sqrt 3 / 10)
    let α₃ := isAlpha3 (1 / 2) (1 / 5) (Real.sqrt 3 / 10)
    let H := isHubbleSol (-(cruzRoot 1 α₁ α₂ α₃ * α₃)⁻¹) 0 1
    let d := -((1 + α₁) / 2) * (1 - Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) *
      isEta α₁ α₂ (H 0)
    HasDerivAt (fun u ↦ (H u) ^ (1 + α₁)) d 0 ∧
      (∀ σ : ℝ, σ ^ 2 = 1 →
        d ≠ -(1 + α₁) * (1 + σ * Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) *
          isEta α₁ α₂ (H 0)) := by
  intro α₁ α₂ α₃ H d
  let a₁ := cruzRoot 1 α₁ α₂ α₃
  rcases fig4_rational_witness with ⟨_, _, hα₁, hα₂, hα₃, hA, hΔ, _, hdyn, _⟩
  have hα₁' : α₁ = -(4 / 3) := hα₁
  have hα₂' : α₂ = 9 / 2 := hα₂
  have hα₃' : α₃ = 243 / 40 := hα₃
  have hA' : isParamA α₁ α₂ α₃ = 1 / 5 := hA
  have hΔ' : 0 < α₂ ^ 2 - 4 * α₃ * (2 + α₁) := hΔ
  have h2 : 2 + α₁ ≠ 0 := by rw [hα₁']; norm_num
  have hα₃_ne : α₃ ≠ 0 := by rw [hα₃']; norm_num
  have ha₁ : a₁ ≠ 0 := cruzRoot_ne_zero (one_pow 2) hα₃_ne h2 hΔ'.le
  have hA_hub : -(a₁ * α₃)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero ha₁ hα₃_ne))
  have h0_mem : (0 : ℝ) ∈ {t | 0 < H t} := t0_mem_isHubbleSol_pos hA_hub one_pos
  have hd_at : HasDerivAt (fun u ↦ (H u) ^ (1 + α₁)) d 0 :=
    (hdyn 0 h0_mem).hasDerivAt ((isOpen_isHubbleSol_pos _ 0 1).mem_nhds h0_mem)
  refine ⟨hd_at, fun σ hσ heq ↦ ?_⟩
  have hH0 : H 0 = 1 := isHubbleSol_at_t0 hA_hub one_ne_zero
  have heta : isEta α₁ α₂ (H 0) = 27 / 4 := by rw [hH0, isEta_apply, hα₁', hα₂']; norm_num
  have hsq : Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃) ^ 2 = 1 / 5 := by
    rw [hA', Real.sq_sqrt (by norm_num)]; norm_num
  have hspos : 0 < Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃) := by
    rw [hA']; exact Real.sqrt_pos.mpr (by norm_num)
  have hfac : -(1 + α₁) * isEta α₁ α₂ (H 0) = 9 / 4 := by rw [heta, hα₁']; norm_num
  have hfac_ne : -(1 + α₁) * isEta α₁ α₂ (H 0) ≠ 0 := by rw [hfac]; norm_num
  have hslope : (1 - Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) / 2 =
      1 + σ * Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃) := by
    refine mul_left_cancel₀ hfac_ne ?_
    calc -(1 + α₁) * isEta α₁ α₂ (H 0) * ((1 - Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) / 2)
        = d := by dsimp [d]; ring
      _ = -(1 + α₁) * (1 + σ * Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) *
            isEta α₁ α₂ (H 0) := heq
      _ = -(1 + α₁) * isEta α₁ α₂ (H 0) *
            (1 + σ * Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃)) := by ring
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · linarith
  · have hs1 : Real.sqrt (1 - 4 * isParamA α₁ α₂ α₃) = 1 := by linarith
    have hs2 := congrArg (· ^ 2) hs1
    linarith

end DynamicWitnessAndErrata

end Papers.arxiv_2310_19209

end
