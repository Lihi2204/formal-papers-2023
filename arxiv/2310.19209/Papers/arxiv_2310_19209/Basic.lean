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

public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Parametric Factorization of Mixed Quadratic-Linear Liénard Equations

General framework from Sections 1 and 2 (and the Abel reduction from Section 3) of
`arXiv:2310.19209v1` by Gabriel Gonzalez Contreras.

## Main declarations

* `Papers.arxiv_2310_19209.IsMixedLienardSolOn`, `Papers.arxiv_2310_19209.IsMixedLienardSol`:
  solution predicates for mixed quadratic-linear Liénard equations
  `x'' + μ * (x')^2 / x + F(x) * x' + G(x) = 0`, reducing to `ODE.IsLienardSolOn` at `μ = 0`.
* `Papers.arxiv_2310_19209.IsGambierSolOn`,
  `Papers.arxiv_2310_19209.isGambierSolOn_const_iff_isMixedLienardSolOn`,
  `Papers.arxiv_2310_19209.isGambierSolOn_const_zero_of_paramFactor`:
  autonomous second-order Gambier equation and its parametric factorization.
* `Papers.arxiv_2310_19209.IsFirstOrderFactorSolOn`,
  `Papers.arxiv_2310_19209.IsSecondOrderFactorSolOn`:
  differential factorization `(D - φ₂(x)) (D - φ₁(x)) z = 0` over `ℝ` and `ℂ`.
* `Papers.arxiv_2310_19209.stdFactorization_iff_isLienardSolOn`,
  `Papers.arxiv_2310_19209.isLienardSolOn_of_stdFirstOrder`,
  `Papers.arxiv_2310_19209.stdQuadrature_eq`:
  standard Rosu–Cornejo-Pérez factorization and quadrature.
* `Papers.arxiv_2310_19209.oddRoot`: real odd-integer `k`-th root on all of `ℝ`.
* `Papers.arxiv_2310_19209.paramFactorization_iff_isMixedLienardSolOn`,
  `Papers.arxiv_2310_19209.paramFactorization_oddRoot_iff_isMixedLienardSolOn`,
  `Papers.arxiv_2310_19209.isMixedLienardSolOn_of_paramFirstOrder`:
  parametric factorization theorems for `(D - φ₂(x)) (D - φ₁(x)) x^(μ+1) = 0`.
* `Papers.arxiv_2310_19209.isMixedLienardSolOn_rpow_of_isLienardSolOn`,
  `Papers.arxiv_2310_19209.isMixedLienardSolOn_oddPow_of_isLienardSolOn`,
  `Papers.arxiv_2310_19209.paramFactorization_zero_iff_stdFactorization`,
  `Papers.arxiv_2310_19209.tendsto_paramFactor_expansion_zero`,
  `Papers.arxiv_2310_19209.paramFactor_abelElim_eq`,
  `Papers.arxiv_2310_19209.abelTransform`,
  `Papers.arxiv_2310_19209.abelEq_of_paramFactorConditions`,
  `Papers.arxiv_2310_19209.paramFactorConditions_of_abelEq`:
  `μ → 0` reduction, space transformations between standard and mixed Liénard equations, and
  Abel reduction.

## Source correspondence

* `Parametric-Factorization-1.tex` (`arXiv:2310.19209v1`):
  `\label{eqi1}` (`ODE.IsLienardSolOn`), `\label{eqi2}` (`IsMixedLienardSolOn`),
  `\label{eqi3}` (`IsGambierSolOn`), `\label{eq0}`–`\label{eq4}` (standard factorization),
  `\label{eqc1}` (parametric factorization),
  `\label{eq15}`–`\label{eq16}` (general Abel equation reduction).

## Formalization Notes

None for the general framework covered in this module.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2310_19209

/-! ### 1. Mixed Liénard and Gambier Solution Predicates -/

section MixedLienardAndGambier

/-- A function `x : ℝ → ℝ` is a solution on `S` of the mixed quadratic-linear Liénard equation
`x'' + μ * (x')^2 / x + F(x) * x' + G(x) = 0`, requiring `x t ≠ 0` on `S`. -/
def IsMixedLienardSolOn (μ : ℝ) (F G : ℝ → ℝ) (S : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, ∀ t ∈ S, x t ≠ 0 ∧ HasDerivWithinAt x (x' t) S t ∧
    HasDerivWithinAt x' (-(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t))) S t

/-- Defining equality for `IsMixedLienardSolOn`. -/
theorem isMixedLienardSolOn_def (μ : ℝ) (F G : ℝ → ℝ) (S : Set ℝ) (x : ℝ → ℝ) :
    IsMixedLienardSolOn μ F G S x =
      (∃ x' : ℝ → ℝ, ∀ t ∈ S, x t ≠ 0 ∧ HasDerivWithinAt x (x' t) S t ∧
        HasDerivWithinAt x' (-(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t))) S t) := by rfl

/-- Equational characterization of `IsMixedLienardSolOn`. -/
@[simp, grind =]
theorem isMixedLienardSolOn_iff {μ : ℝ} {F G : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ} :
    IsMixedLienardSolOn μ F G S x ↔
      ∃ x' : ℝ → ℝ, ∀ t ∈ S, x t ≠ 0 ∧ HasDerivWithinAt x (x' t) S t ∧
        HasDerivWithinAt x' (-(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t))) S t :=
  Iff.rfl

/-- Global mixed quadratic-linear Liénard solution predicate on `ℝ`. -/
def IsMixedLienardSol (μ : ℝ) (F G : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, ∀ t : ℝ, x t ≠ 0 ∧ HasDerivAt x (x' t) t ∧
    HasDerivAt x' (-(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t))) t

/-- Defining equality for `IsMixedLienardSol`. -/
theorem isMixedLienardSol_def (μ : ℝ) (F G : ℝ → ℝ) (x : ℝ → ℝ) :
    IsMixedLienardSol μ F G x =
      (∃ x' : ℝ → ℝ, ∀ t : ℝ, x t ≠ 0 ∧ HasDerivAt x (x' t) t ∧
        HasDerivAt x' (-(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t))) t) := by rfl

/-- Equational characterization of `IsMixedLienardSol`. -/
@[simp, grind =]
theorem isMixedLienardSol_iff {μ : ℝ} {F G : ℝ → ℝ} {x : ℝ → ℝ} :
    IsMixedLienardSol μ F G x ↔
      ∃ x' : ℝ → ℝ, ∀ t : ℝ, x t ≠ 0 ∧ HasDerivAt x (x' t) t ∧
        HasDerivAt x' (-(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t))) t :=
  Iff.rfl

/-- Solving the mixed Liénard equation on `Set.univ` is equivalent to solving it globally. -/
theorem isMixedLienardSolOn_univ_iff (μ : ℝ) (F G : ℝ → ℝ) (x : ℝ → ℝ) :
    IsMixedLienardSolOn μ F G univ x ↔ IsMixedLienardSol μ F G x := by
  simp only [isMixedLienardSolOn_iff, isMixedLienardSol_iff, mem_univ, forall_const,
    hasDerivWithinAt_univ]

/-- Restricting a mixed Liénard solution from `S₂` to any subset `S₁ ⊆ S₂`. -/
theorem IsMixedLienardSolOn.mono {μ : ℝ} {F G : ℝ → ℝ} {S₁ S₂ : Set ℝ} {x : ℝ → ℝ}
    (h : IsMixedLienardSolOn μ F G S₂ x) (hsub : S₁ ⊆ S₂) : IsMixedLienardSolOn μ F G S₁ x :=
  let ⟨x', hx⟩ := h
  ⟨x', fun t ht ↦ let ⟨hne, h1, h2⟩ := hx t (hsub ht); ⟨hne, h1.mono hsub, h2.mono hsub⟩⟩

/-- Congruence of `IsMixedLienardSolOn` under agreement of `F` and `G` along `x`. -/
theorem IsMixedLienardSolOn.congr_coeffs {μ : ℝ} {F₁ F₂ G₁ G₂ : ℝ → ℝ} {S : Set ℝ}
    {x : ℝ → ℝ} (h : IsMixedLienardSolOn μ F₁ G₁ S x)
    (hF : ∀ t ∈ S, F₁ (x t) = F₂ (x t)) (hG : ∀ t ∈ S, G₁ (x t) = G₂ (x t)) :
    IsMixedLienardSolOn μ F₂ G₂ S x := by
  rcases h with ⟨x', hx⟩
  refine ⟨x', fun t ht ↦ ?_⟩
  rcases hx t ht with ⟨hne, h1, h2⟩
  refine ⟨hne, h1, ?_⟩
  rwa [← hF t ht, ← hG t ht]

/-- At `μ = 0`, any mixed Liénard solution is a standard Liénard solution (`ODE.IsLienardSolOn`).
-/
theorem IsMixedLienardSolOn.to_odeLienardSolOn {f g : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ}
    (h : IsMixedLienardSolOn 0 f g S x) : ODE.IsLienardSolOn f g S x := by
  rcases h with ⟨x', hx⟩
  refine ⟨x', fun t ht ↦ (hx t ht).2.1, fun t ht ↦ ?_⟩
  simpa using (hx t ht).2.2

/-- Conversely, a nowhere-vanishing standard Liénard solution on `S` solves the `μ = 0` mixed
Liénard equation on `S`. -/
theorem isMixedLienardSolOn_zero_of_odeLienardSolOn {f g : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ}
    (h : ODE.IsLienardSolOn f g S x) (hne : ∀ t ∈ S, x t ≠ 0) :
    IsMixedLienardSolOn 0 f g S x := by
  rcases h with ⟨x', hx, hx'⟩
  refine ⟨x', fun t ht ↦ ⟨hne t ht, hx t ht, ?_⟩⟩
  simpa using hx' t ht

/-- A function `x : ℝ → ℝ` solves the second-order Gambier equation on `S` with parameter `n ≠ 0`,
coefficient functions `a b c : ℝ → ℝ`, and constant `σ`. -/
def IsGambierSolOn (n : ℝ) (a b c : ℝ → ℝ) (σ : ℝ) (S : Set ℝ) (x : ℝ → ℝ) : Prop :=
  n ≠ 0 ∧ ∃ x' a' : ℝ → ℝ, ∀ t ∈ S, x t ≠ 0 ∧ HasDerivWithinAt x (x' t) S t ∧
    HasDerivWithinAt a (a' t) S t ∧
    HasDerivWithinAt x'
      ((n - 1) / n * ((x' t) ^ 2 / x t) +
        ((n + 2) / n * a t * x t - (n - 2) / n * (σ / x t) + b t) * x' t -
        a t ^ 2 / n * x t ^ 3 + (a' t - a t * b t) * x t ^ 2 +
        (c t * n - 2 * a t * σ / n) * x t - b t * σ - σ ^ 2 / (n * x t)) S t

/-- Defining equality for `IsGambierSolOn`. -/
theorem isGambierSolOn_def (n : ℝ) (a b c : ℝ → ℝ) (σ : ℝ) (S : Set ℝ) (x : ℝ → ℝ) :
    IsGambierSolOn n a b c σ S x =
      (n ≠ 0 ∧ ∃ x' a' : ℝ → ℝ, ∀ t ∈ S, x t ≠ 0 ∧ HasDerivWithinAt x (x' t) S t ∧
        HasDerivWithinAt a (a' t) S t ∧
        HasDerivWithinAt x'
          ((n - 1) / n * ((x' t) ^ 2 / x t) +
            ((n + 2) / n * a t * x t - (n - 2) / n * (σ / x t) + b t) * x' t -
            a t ^ 2 / n * x t ^ 3 + (a' t - a t * b t) * x t ^ 2 +
            (c t * n - 2 * a t * σ / n) * x t - b t * σ - σ ^ 2 / (n * x t)) S t) := by rfl

/-- Equational characterization of `IsGambierSolOn`. -/
@[simp, grind =]
theorem isGambierSolOn_iff {n : ℝ} {a b c : ℝ → ℝ} {σ : ℝ} {S : Set ℝ} {x : ℝ → ℝ} :
    IsGambierSolOn n a b c σ S x ↔
      n ≠ 0 ∧ ∃ x' a' : ℝ → ℝ, ∀ t ∈ S, x t ≠ 0 ∧ HasDerivWithinAt x (x' t) S t ∧
        HasDerivWithinAt a (a' t) S t ∧
        HasDerivWithinAt x'
          ((n - 1) / n * ((x' t) ^ 2 / x t) +
            ((n + 2) / n * a t * x t - (n - 2) / n * (σ / x t) + b t) * x' t -
            a t ^ 2 / n * x t ^ 3 + (a' t - a t * b t) * x t ^ 2 +
            (c t * n - 2 * a t * σ / n) * x t - b t * σ - σ ^ 2 / (n * x t)) S t :=
  Iff.rfl

/-- An autonomous second-order Gambier equation (with constant parameters `a₀, b₀, c₀`) is an
exact mixed quadratic-linear Liénard equation on any open set `S`. -/
theorem isGambierSolOn_const_iff_isMixedLienardSolOn {n a₀ b₀ c₀ σ : ℝ} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {x : ℝ → ℝ} :
    IsGambierSolOn n (fun _ ↦ a₀) (fun _ ↦ b₀) (fun _ ↦ c₀) σ S x ↔
      IsMixedLienardSolOn (-((n - 1) / n))
        (fun u ↦ -((n + 2) / n * a₀ * u - (n - 2) / n * (σ / u) + b₀))
        (fun u ↦ a₀ ^ 2 / n * u ^ 3 + a₀ * b₀ * u ^ 2 - (c₀ * n - 2 * a₀ * σ / n) * u +
          b₀ * σ + σ ^ 2 / (n * u))
        S x := by
  constructor
  · rintro ⟨_, x', a', hx⟩
    refine ⟨x', fun t ht ↦ ?_⟩
    rcases hx t ht with ⟨hxne, hx', ha', hx''⟩
    have ha0 : a' t = 0 :=
      (hS.uniqueDiffWithinAt ht).eq_deriv S ha' (hasDerivWithinAt_const t S a₀)
    refine ⟨hxne, hx', ?_⟩
    convert hx'' using 2
    rw [ha0]; ring
  · intro h
    rcases h with ⟨x', hx⟩
    refine ⟨hn, x', fun _ ↦ 0, fun t ht ↦ ?_⟩
    rcases hx t ht with ⟨hxne, hx', hx''⟩
    refine ⟨hxne, hx', hasDerivWithinAt_const t S a₀, ?_⟩
    convert hx'' using 2
    ring

end MixedLienardAndGambier

/-! ### 2. Factorized Differential Operators and Standard Factorization -/

section FactorOperators

/-- First-order operator factorization predicate `(D - φ₁(x)) z = 0` on `S`, over `𝕜` (`ℝ` or
`ℂ`). -/
def IsFirstOrderFactorSolOn {𝕜 : Type*} [RCLike 𝕜] (x : ℝ → ℝ) (φ₁ : ℝ → 𝕜) (z : ℝ → 𝕜)
    (S : Set ℝ) : Prop :=
  ∃ z' : ℝ → 𝕜, ∀ t ∈ S, HasDerivWithinAt z (z' t) S t ∧ z' t - φ₁ (x t) * z t = 0

/-- Defining equality for `IsFirstOrderFactorSolOn`. -/
theorem isFirstOrderFactorSolOn_def {𝕜 : Type*} [RCLike 𝕜] (x : ℝ → ℝ) (φ₁ : ℝ → 𝕜)
    (z : ℝ → 𝕜) (S : Set ℝ) :
    IsFirstOrderFactorSolOn x φ₁ z S =
      (∃ z' : ℝ → 𝕜, ∀ t ∈ S, HasDerivWithinAt z (z' t) S t ∧ z' t - φ₁ (x t) * z t = 0) := by
  rfl

/-- Equational characterization of `IsFirstOrderFactorSolOn`. -/
@[simp, grind =]
theorem isFirstOrderFactorSolOn_iff {𝕜 : Type*} [RCLike 𝕜] {x : ℝ → ℝ} {φ₁ : ℝ → 𝕜}
    {z : ℝ → 𝕜} {S : Set ℝ} :
    IsFirstOrderFactorSolOn x φ₁ z S ↔
      ∃ z' : ℝ → 𝕜, ∀ t ∈ S, HasDerivWithinAt z (z' t) S t ∧ z' t - φ₁ (x t) * z t = 0 :=
  Iff.rfl

/-- Second-order operator factorization predicate `(D - φ₂(x)) (D - φ₁(x)) z = 0` on `S`, over
`𝕜` (`ℝ` or `ℂ`). -/
def IsSecondOrderFactorSolOn {𝕜 : Type*} [RCLike 𝕜] (x : ℝ → ℝ) (φ₁ φ₂ : ℝ → 𝕜) (z : ℝ → 𝕜)
    (S : Set ℝ) : Prop :=
  ∃ z' y' : ℝ → 𝕜, ∀ t ∈ S, HasDerivWithinAt z (z' t) S t ∧
    HasDerivWithinAt (fun s ↦ z' s - φ₁ (x s) * z s) (y' t) S t ∧
    y' t - φ₂ (x t) * (z' t - φ₁ (x t) * z t) = 0

/-- Defining equality for `IsSecondOrderFactorSolOn`. -/
theorem isSecondOrderFactorSolOn_def {𝕜 : Type*} [RCLike 𝕜] (x : ℝ → ℝ) (φ₁ φ₂ : ℝ → 𝕜)
    (z : ℝ → 𝕜) (S : Set ℝ) :
    IsSecondOrderFactorSolOn x φ₁ φ₂ z S =
      (∃ z' y' : ℝ → 𝕜, ∀ t ∈ S, HasDerivWithinAt z (z' t) S t ∧
        HasDerivWithinAt (fun s ↦ z' s - φ₁ (x s) * z s) (y' t) S t ∧
        y' t - φ₂ (x t) * (z' t - φ₁ (x t) * z t) = 0) := by
  rfl

/-- Equational characterization of `IsSecondOrderFactorSolOn`. -/
@[simp, grind =]
theorem isSecondOrderFactorSolOn_iff {𝕜 : Type*} [RCLike 𝕜] {x : ℝ → ℝ} {φ₁ φ₂ : ℝ → 𝕜}
    {z : ℝ → 𝕜} {S : Set ℝ} :
    IsSecondOrderFactorSolOn x φ₁ φ₂ z S ↔
      ∃ z' y' : ℝ → 𝕜, ∀ t ∈ S, HasDerivWithinAt z (z' t) S t ∧
        HasDerivWithinAt (fun s ↦ z' s - φ₁ (x s) * z s) (y' t) S t ∧
        y' t - φ₂ (x t) * (z' t - φ₁ (x t) * z t) = 0 :=
  Iff.rfl

/-- Any solution of the first-order factor `(D - φ₁(x)) z = 0` automatically solves the
second-order factorized equation `(D - φ₂(x)) (D - φ₁(x)) z = 0` for any `φ₂`. -/
theorem IsFirstOrderFactorSolOn.isSecondOrderFactorSolOn {𝕜 : Type*} [RCLike 𝕜]
    {x : ℝ → ℝ} {φ₁ : ℝ → 𝕜} (φ₂ : ℝ → 𝕜) {z : ℝ → 𝕜} {S : Set ℝ}
    (h : IsFirstOrderFactorSolOn x φ₁ z S) :
    IsSecondOrderFactorSolOn x φ₁ φ₂ z S := by
  rcases h with ⟨z', hz⟩
  refine ⟨z', fun _ ↦ 0, fun t ht ↦ ?_⟩
  have h0 : EqOn (fun s ↦ z' s - φ₁ (x s) * z s) (fun _ ↦ 0) S := fun s hs ↦ (hz s hs).2
  refine ⟨(hz t ht).1, (hasDerivWithinAt_const t S 0).congr h0 (h0 ht), ?_⟩
  rw [(hz t ht).2, mul_zero, sub_zero]

/-- Expansion of the first-order factor derivative `D (q' - φ₁(q) q)` over `ℝ` or `ℂ`. -/
theorem hasDerivWithinAt_stdFactor {𝕜 : Type*} [RCLike 𝕜] {q q' q'' : ℝ → ℝ}
    {φ₁ φ₁' : ℝ → 𝕜} {S : Set ℝ}
    (hq' : ∀ t ∈ S, HasDerivWithinAt q (q' t) S t)
    (hq'' : ∀ t ∈ S, HasDerivWithinAt q' (q'' t) S t)
    (hφ₁ : ∀ t ∈ S, HasDerivAt φ₁ (φ₁' (q t)) (q t)) :
    ∀ t ∈ S, HasDerivWithinAt
      (fun s ↦ (q' s : 𝕜) - φ₁ (q s) * (q s : 𝕜))
      ((q'' t : 𝕜) - (φ₁ (q t) + (q t : 𝕜) * φ₁' (q t)) * (q' t : 𝕜)) S t := by
  intro t ht
  have hqc : HasDerivWithinAt (fun s ↦ (q s : 𝕜)) (q' t : 𝕜) S t := by
    simpa [Algebra.smul_def, RCLike.algebraMap_eq_ofReal] using (hq' t ht).smul_const (1 : 𝕜)
  have hqc' : HasDerivWithinAt (fun s ↦ (q' s : 𝕜)) (q'' t : 𝕜) S t := by
    simpa [Algebra.smul_def, RCLike.algebraMap_eq_ofReal] using (hq'' t ht).smul_const (1 : 𝕜)
  have hφ_comp : HasDerivWithinAt (fun s ↦ φ₁ (q s)) (φ₁' (q t) * (q' t : 𝕜)) S t := by
    have h1 := (hφ₁ t ht).scomp_hasDerivWithinAt t (hq' t ht)
    simpa [Function.comp_def, Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_comm] using h1
  refine (hqc'.sub (hφ_comp.mul hqc)).congr_deriv ?_
  ring

/-- **Standard factorization equivalence**: under the Rosu–Cornejo-Pérez conditions
`φ₁(q) + φ₂(q) + q * φ₁'(q) = -f(q)` and `q * φ₁(q) * φ₂(q) = g(q)`, a twice-differentiable
function `q` solves `(D - φ₂(q)) (D - φ₁(q)) q = 0` on an open set `S` if and only if it solves
the standard Liénard equation `ODE.IsLienardSolOn f g S q`. -/
theorem stdFactorization_iff_isLienardSolOn {f g φ₁ φ₁' φ₂ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hφ₁ : ∀ u, HasDerivAt φ₁ (φ₁' u) u)
    (hc₁ : ∀ u, φ₁ u + φ₂ u + u * φ₁' u = -f u)
    (hc₂ : ∀ u, u * (φ₁ u * φ₂ u) = g u)
    {q : ℝ → ℝ} (hq2 : ∃ q' q'' : ℝ → ℝ,
      ∀ t ∈ S, HasDerivWithinAt q (q' t) S t ∧ HasDerivWithinAt q' (q'' t) S t) :
    IsSecondOrderFactorSolOn q φ₁ φ₂ q S ↔ ODE.IsLienardSolOn f g S q := by
  rcases hq2 with ⟨q', q'', hq⟩
  have hexp := hasDerivWithinAt_stdFactor
    (fun t ht ↦ (hq t ht).1) (fun t ht ↦ (hq t ht).2) (fun t _ ↦ hφ₁ (q t))
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hexp
  constructor
  · rintro ⟨z', y', hz⟩
    refine ⟨q', fun t ht ↦ (hq t ht).1, fun t ht ↦ ?_⟩
    have hz_eq : EqOn z' q' S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hz s hs).1 (hq s hs).1
    have hy'_eq : y' t = q'' t - (φ₁ (q t) + q t * φ₁' (q t)) * q' t := by
      have hd1 : HasDerivWithinAt (fun s ↦ z' s - φ₁ (q s) * q s) (y' t) S t := (hz t ht).2.1
      have hd2 : HasDerivWithinAt (fun s ↦ q' s - φ₁ (q s) * q s) (y' t) S t :=
        hd1.congr (fun s hs ↦ by rw [hz_eq hs]) (by rw [hz_eq ht])
      exact (hS.uniqueDiffWithinAt ht).eq_deriv S hd2 (hexp t ht)
    have hres := (hz t ht).2.2
    rw [hy'_eq, hz_eq ht] at hres
    have hq''_eq : q'' t = -(f (q t) * q' t + g (q t)) := by
      have h1 := hc₁ (q t)
      have h2 := hc₂ (q t)
      linear_combination hres + q' t * h1 - h2
    rw [← hq''_eq]
    exact (hq t ht).2
  · intro hl
    rcases hl with ⟨w', hw₁, hw₂⟩
    refine ⟨w', fun t ↦ -(f (q t) * w' t + g (q t)) - (φ₁ (q t) + q t * φ₁' (q t)) * w' t,
      fun t ht ↦ ?_⟩
    have hw_eq : EqOn w' q' S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hw₁ s hs) (hq s hs).1
    have hq''_eq : q'' t = -(f (q t) * w' t + g (q t)) :=
      (hS.uniqueDiffWithinAt ht).eq_deriv S (hq t ht).2
        ((hw₂ t ht).congr (fun s hs ↦ (hw_eq hs).symm) (hw_eq ht).symm)
    refine ⟨hw₁ t ht, ?_, ?_⟩
    · have hexp_w : HasDerivWithinAt (fun s ↦ w' s - φ₁ (q s) * q s)
          (q'' t - (φ₁ (q t) + q t * φ₁' (q t)) * q' t) S t :=
        (hexp t ht).congr (fun s hs ↦ by rw [hw_eq hs]) (by rw [hw_eq ht])
      simpa [hq''_eq, hw_eq ht] using hexp_w
    · have h1 := hc₁ (q t)
      have h2 := hc₂ (q t)
      linear_combination -w' t * h1 + h2

/-- Any solution of `(D - φ₁(q)) q = 0` on `S` solves `ODE.IsLienardSolOn f g S q` under the
standard factorization conditions. -/
theorem isLienardSolOn_of_stdFirstOrder {f g φ₁ φ₁' φ₂ : ℝ → ℝ} {S : Set ℝ}
    (hφ₁ : ∀ u, HasDerivAt φ₁ (φ₁' u) u)
    (hc₁ : ∀ u, φ₁ u + φ₂ u + u * φ₁' u = -f u)
    (hc₂ : ∀ u, u * (φ₁ u * φ₂ u) = g u)
    {q : ℝ → ℝ} (h1 : IsFirstOrderFactorSolOn q φ₁ q S) :
    ODE.IsLienardSolOn f g S q := by
  rcases h1 with ⟨q', hq⟩
  refine ⟨q', fun t ht ↦ (hq t ht).1, fun t ht ↦ ?_⟩
  have hq'_eq : EqOn q' (fun s ↦ φ₁ (q s) * q s) S := fun s hs ↦ sub_eq_zero.mp (hq s hs).2
  have hd_eq : HasDerivWithinAt (fun s ↦ φ₁ (q s) * q s)
      ((φ₁ (q t) + q t * φ₁' (q t)) * q' t) S t := by
    have hφ_comp : HasDerivWithinAt (fun s ↦ φ₁ (q s)) (φ₁' (q t) * q' t) S t :=
      (hφ₁ (q t)).comp_hasDerivWithinAt t (hq t ht).1
    refine (hφ_comp.mul (hq t ht).1).congr_deriv ?_
    ring
  have hq'' : HasDerivWithinAt q' ((φ₁ (q t) + q t * φ₁' (q t)) * q' t) S t :=
    hd_eq.congr hq'_eq (hq'_eq ht)
  refine hq''.congr_deriv ?_
  have hq't : q' t = φ₁ (q t) * q t := hq'_eq ht
  have h1 := hc₁ (q t)
  have h2 := hc₂ (q t)
  rw [hq't]
  linear_combination (φ₁ (q t) * q t) * h1 - h2

/-- **Standard quadrature formula**: if `q` solves `(D - φ₁(q)) q = 0` on `[t₀, t₁]`
with `s ↦ s * φ₁(s)` continuous and nowhere zero along `q '' [t₀, t₁]`, then
`∫ s in (q t₀)..(q t₁), (s * φ₁ s)⁻¹ = t₁ - t₀`. -/
theorem stdQuadrature_eq {φ₁ q : ℝ → ℝ} {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁)
    (h1 : IsFirstOrderFactorSolOn q φ₁ q (Icc t₀ t₁))
    (hcont : ContinuousOn (fun s ↦ s * φ₁ s) (q '' Icc t₀ t₁))
    (hne : ∀ t ∈ Icc t₀ t₁, q t * φ₁ (q t) ≠ 0) :
    ∫ s in (q t₀)..(q t₁), (s * φ₁ s)⁻¹ = t₁ - t₀ := by
  rcases h1 with ⟨q', hq⟩
  have hq'_eq : ∀ t ∈ Icc t₀ t₁, q' t = q t * φ₁ (q t) := fun t ht ↦ by
    have hsub := sub_eq_zero.mp (hq t ht).2
    linarith
  have hq_cont : ContinuousOn q (Icc t₀ t₁) := fun t ht ↦ (hq t ht).1.continuousWithinAt
  have hq'_cont : ContinuousOn q' (Icc t₀ t₁) := by
    refine ContinuousOn.congr (hcont.comp hq_cont (mapsTo_image q (Icc t₀ t₁))) ?_
    intro t ht; exact hq'_eq t ht
  have hinv_cont : ContinuousOn (fun s ↦ (s * φ₁ s)⁻¹) (q '' Icc t₀ t₁) := by
    refine hcont.inv₀ ?_
    rintro s ⟨t, ht, rfl⟩
    exact hne t ht
  have hq_ioo : ∀ t ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivWithinAt q (q' t) (Ioi t) t := by
    intro t ht
    rw [min_eq_left hle, max_eq_right hle] at ht
    exact ((hq t (Ioo_subset_Icc_self ht)).1.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := t₀) (b := t₁)
    (by rw [uIcc_of_le hle]; exact hq_cont) hq_ioo
    (by rw [uIcc_of_le hle]; exact hq'_cont) (by rw [uIcc_of_le hle]; exact hinv_cont)
  rw [← hsub]
  have hcongr : ∫ t in t₀..t₁, ((fun s ↦ (s * φ₁ s)⁻¹) ∘ q) t * q' t = ∫ _ in t₀..t₁, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Icc t₀ t₁ := by rw [uIcc_of_le hle] at ht; exact ht
    simp only [Function.comp_apply]
    rw [hq'_eq t ht', inv_mul_cancel₀ (hne t ht')]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

end FactorOperators

/-! ### 3. Real Odd-Integer Root and Parametric Factorization -/

section ParametricFactorization

/-- Real odd-integer `k`-th root defined on all of `ℝ` by `x ↦ sgn(x) * |x|^(1/k)`. -/
def oddRoot (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / (k : ℝ)) else -((-x) ^ (1 / (k : ℝ)))

/-- Defining equality for `oddRoot`. -/
theorem oddRoot_def (k : ℕ) :
    oddRoot k = fun x ↦ if 0 ≤ x then x ^ (1 / (k : ℝ)) else -((-x) ^ (1 / (k : ℝ))) := by rfl

/-- Evaluation lemma for `oddRoot`. -/
theorem oddRoot_apply (k : ℕ) (x : ℝ) :
    oddRoot k x = if 0 ≤ x then x ^ (1 / (k : ℝ)) else -((-x) ^ (1 / (k : ℝ))) := by rfl

/-- `oddRoot k` vanishes at `0` for `k ≠ 0`. -/
@[simp]
theorem oddRoot_zero {k : ℕ} (hk : k ≠ 0) : oddRoot k 0 = 0 := by
  have hk0 : (k : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [oddRoot_apply, le_refl, ↓reduceIte, one_div]
  exact Real.zero_rpow hk0

/-- Formula for `oddRoot k x` when `0 ≤ x`. -/
theorem oddRoot_of_nonneg {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    oddRoot k x = x ^ (1 / (k : ℝ)) := by
  simp only [oddRoot_apply, hx, ↓reduceIte]

/-- Formula for `oddRoot k x` when `x < 0`. -/
theorem oddRoot_of_neg {k : ℕ} {x : ℝ} (hx : x < 0) :
    oddRoot k x = -((-x) ^ (1 / (k : ℝ))) := by
  simp only [oddRoot_apply, not_le.mpr hx, ↓reduceIte]

/-- Raising `oddRoot k x` to the `k`-th power recovers `x` whenever `k` is odd. -/
theorem oddRoot_pow {k : ℕ} (hk : Odd k) (x : ℝ) : (oddRoot k x) ^ k = x := by
  have hkpos : (k : ℝ) ≠ 0 := by
    rcases hk with ⟨m, rfl⟩
    positivity
  by_cases hx : 0 ≤ x
  · rw [oddRoot_of_nonneg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx,
      one_div_mul_cancel hkpos, Real.rpow_one]
  · have hx' : 0 ≤ -x := by linarith
    rw [oddRoot_of_neg (not_le.mp hx), hk.neg_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hx', one_div_mul_cancel hkpos, Real.rpow_one, neg_neg]

/-- `oddRoot k` inverts `q ↦ q ^ k` on all of `ℝ` when `k` is odd. -/
theorem oddRoot_pow_self {k : ℕ} (hk : Odd k) (q : ℝ) : oddRoot k (q ^ k) = q := by
  have hkpos : (k : ℝ) ≠ 0 := by
    rcases hk with ⟨m, rfl⟩
    positivity
  by_cases hq : 0 ≤ q
  · have hqp : 0 ≤ q ^ k := pow_nonneg hq k
    rw [oddRoot_of_nonneg hqp, ← Real.rpow_natCast q k, ← Real.rpow_mul hq,
      mul_one_div_cancel hkpos, Real.rpow_one]
  · have hq' : q < 0 := not_le.mp hq
    have hqn : q ^ k < 0 := hk.pow_neg_iff.mpr hq'
    have hq_nonneg : 0 ≤ -q := by linarith
    rw [oddRoot_of_neg hqn, ← hk.neg_pow, ← Real.rpow_natCast (-q) k,
      ← Real.rpow_mul hq_nonneg, mul_one_div_cancel hkpos, Real.rpow_one, neg_neg]

/-- `oddRoot k x ≠ 0` if and only if `x ≠ 0` when `k` is odd. -/
theorem oddRoot_ne_zero_iff {k : ℕ} (hk : Odd k) {x : ℝ} : oddRoot k x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx, oddRoot_zero hk.pos.ne'] at h
    exact h rfl
  · intro hx h0
    have hpow := congrArg (· ^ k) h0
    rw [oddRoot_pow hk, zero_pow hk.pos.ne'] at hpow
    exact hx hpow

/-- Derivative of `oddRoot k` at every `x ≠ 0` for `k ≥ 1`. -/
theorem hasDerivAt_oddRoot {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (oddRoot k) ((1 / (k : ℝ)) * (oddRoot k x / x)) x := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hev : oddRoot k =ᶠ[nhds x] fun y ↦ -((-y) ^ (1 / (k : ℝ))) := by
      filter_upwards [Iio_mem_nhds hxneg] with y hy
      exact oddRoot_of_neg hy
    have hneg_pos : 0 < -x := neg_pos.mpr hxneg
    have h1 := (Real.hasDerivAt_rpow_const (p := 1 / (k : ℝ))
      (Or.inl hneg_pos.ne')).comp x (hasDerivAt_neg x)
    have hrpow : HasDerivAt (fun y : ℝ ↦ -((-y) ^ (1 / (k : ℝ))))
        (-((1 / (k : ℝ)) * (-x) ^ (1 / (k : ℝ) - 1) * (-1))) x :=
      h1.neg
    refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [oddRoot_of_neg hxneg, Real.rpow_sub hneg_pos, Real.rpow_one]
    field_simp [hneg_pos.ne', hkR]
  · exact absurd rfl hx
  · have hev : oddRoot k =ᶠ[nhds x] fun y ↦ y ^ (1 / (k : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hxpos] with y hy
      exact oddRoot_of_nonneg hy.le
    have hrpow := Real.hasDerivAt_rpow_const (p := 1 / (k : ℝ)) (Or.inl hxpos.ne')
    refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [oddRoot_of_nonneg hxpos.le, Real.rpow_sub hxpos, Real.rpow_one]

/-- Unified expansion identity for the parametric factorization operator
`(D - φ₂(x)) (D - φ₁(x)) z = 0` when `z = x * w`, `z' = (μ + 1) * w * x'`, and
`w' = μ * w / x * x'`. -/
private lemma hasDerivWithinAt_paramFactorAux {𝕜 : Type*} [RCLike 𝕜] {μ : ℝ} (hμ : μ + 1 ≠ 0)
    {x x' x'' : ℝ → ℝ} {w z : ℝ → 𝕜} {φ₁ φ₁' φ₂ : ℝ → 𝕜} {S : Set ℝ}
    (hxne : ∀ t ∈ S, x t ≠ 0)
    (hz_eq : ∀ t ∈ S, z t = (x t : 𝕜) * w t)
    (hx' : ∀ t ∈ S, HasDerivWithinAt x (x' t) S t)
    (hx'' : ∀ t ∈ S, HasDerivWithinAt x' (x'' t) S t)
    (hw : ∀ t ∈ S, HasDerivWithinAt w ((μ : 𝕜) * w t / (x t : 𝕜) * (x' t : 𝕜)) S t)
    (hφ₁ : ∀ t ∈ S, HasDerivAt φ₁ (φ₁' (x t)) (x t)) :
    ∀ t ∈ S,
      HasDerivWithinAt z (((μ + 1 : ℝ) : 𝕜) * w t * (x' t : 𝕜)) S t ∧
      HasDerivWithinAt
        (fun s ↦ ((μ + 1 : ℝ) : 𝕜) * w s * (x' s : 𝕜) - φ₁ (x s) * z s)
        ((((μ + 1 : ℝ) : 𝕜) * w t * ((x'' t : 𝕜) + (μ : 𝕜) * (x' t : 𝕜) ^ 2 / (x t : 𝕜) -
          (φ₁ (x t) + φ₂ (x t) + (x t : 𝕜) / ((μ + 1 : ℝ) : 𝕜) * φ₁' (x t)) * (x' t : 𝕜) +
          (x t : 𝕜) / ((μ + 1 : ℝ) : 𝕜) * φ₁ (x t) * φ₂ (x t))) +
          φ₂ (x t) * (((μ + 1 : ℝ) : 𝕜) * w t * (x' t : 𝕜) - φ₁ (x t) * z t)) S t := by
  intro t ht
  have hμ1 : (μ : 𝕜) + 1 ≠ 0 := by exact_mod_cast hμ
  have hxt : (x t : 𝕜) ≠ 0 := by exact_mod_cast hxne t ht
  have hxc : HasDerivWithinAt (fun s ↦ (x s : 𝕜)) (x' t : 𝕜) S t := by
    simpa [Algebra.smul_def, RCLike.algebraMap_eq_ofReal] using (hx' t ht).smul_const (1 : 𝕜)
  have hxc' : HasDerivWithinAt (fun s ↦ (x' s : 𝕜)) (x'' t : 𝕜) S t := by
    simpa [Algebra.smul_def, RCLike.algebraMap_eq_ofReal] using (hx'' t ht).smul_const (1 : 𝕜)
  have hz_d : HasDerivWithinAt z (((μ + 1 : ℝ) : 𝕜) * w t * (x' t : 𝕜)) S t := by
    have hprod := (hxc.mul (hw t ht)).congr (f₁ := z) (fun s hs ↦ hz_eq s hs) (hz_eq t ht)
    refine hprod.congr_deriv ?_
    push_cast
    field_simp [hxt]
    ring
  refine ⟨hz_d, ?_⟩
  have hz'_d : HasDerivWithinAt (fun s ↦ ((μ + 1 : ℝ) : 𝕜) * w s * (x' s : 𝕜))
      (((μ + 1 : ℝ) : 𝕜) * (w t * (x'' t : 𝕜) +
        (μ : 𝕜) * w t / (x t : 𝕜) * (x' t : 𝕜) ^ 2)) S t := by
    have h1 := ((hw t ht).const_mul ((μ + 1 : ℝ) : 𝕜)).mul hxc'
    refine h1.congr_deriv ?_
    ring
  have hφ_comp : HasDerivWithinAt (fun s ↦ φ₁ (x s)) (φ₁' (x t) * (x' t : 𝕜)) S t := by
    have h1 := (hφ₁ t ht).scomp_hasDerivWithinAt t (hx' t ht)
    simpa [Function.comp_def, Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_comm] using h1
  have hprod_φz := hφ_comp.mul hz_d
  refine (hz'_d.sub hprod_φz).congr_deriv ?_
  rw [hz_eq t ht]
  push_cast
  field_simp [hμ1, hxt]
  ring

/-- **Parametric factorization theorem** on positive real solutions `x(t) > 0`: for `μ ≠ -1` and
functions `φ₁, φ₂` satisfying `φ₁(u) + φ₂(u) + u / (μ + 1) * φ₁'(u) = -F(u)` and
`u / (μ + 1) * φ₁(u) * φ₂(u) = G(u)`, `(D - φ₂(x)) (D - φ₁(x)) x^(μ+1) = 0` on an open set `S` if
and only if `IsMixedLienardSolOn μ F G S x`. -/
theorem paramFactorization_iff_isMixedLienardSolOn {μ : ℝ} (hμ : μ + 1 ≠ 0)
    {F G φ₁ φ₁' φ₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hφ₁ : ∀ u > 0, HasDerivAt φ₁ (φ₁' u) u)
    (hc₁ : ∀ u > 0, φ₁ u + φ₂ u + u / (μ + 1) * φ₁' u = -F u)
    (hc₂ : ∀ u > 0, u / (μ + 1) * (φ₁ u * φ₂ u) = G u)
    {x : ℝ → ℝ} (hxpos : ∀ t ∈ S, 0 < x t)
    (hx2 : ∃ x' x'' : ℝ → ℝ,
      ∀ t ∈ S, HasDerivWithinAt x (x' t) S t ∧ HasDerivWithinAt x' (x'' t) S t) :
    IsSecondOrderFactorSolOn x φ₁ φ₂ (fun t ↦ (x t) ^ (μ + 1)) S ↔
      IsMixedLienardSolOn μ F G S x := by
  rcases hx2 with ⟨x', x'', hx⟩
  have hw : ∀ t ∈ S, HasDerivWithinAt (fun s ↦ (x s) ^ μ)
      (μ * (x t) ^ μ / x t * x' t) S t := by
    intro t ht
    have hxt : 0 < x t := hxpos t ht
    have hr := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hxt.ne')).comp_hasDerivWithinAt t
      (hx t ht).1
    refine hr.congr_deriv ?_
    rw [Real.rpow_sub hxt, Real.rpow_one]
    ring
  have haux := hasDerivWithinAt_paramFactorAux (𝕜 := ℝ) (φ₂ := φ₂) hμ
    (fun t ht ↦ (hxpos t ht).ne')
    (fun t ht ↦ by
      change (x t) ^ (μ + 1) = x t * (x t) ^ μ
      rw [Real.rpow_add (hxpos t ht), Real.rpow_one, mul_comm])
    (fun t ht ↦ (hx t ht).1) (fun t ht ↦ (hx t ht).2) hw
    (fun t ht ↦ hφ₁ (x t) (hxpos t ht))
  simp only [RCLike.ofReal_real_eq_id, id_eq] at haux
  constructor
  · rintro ⟨z', y', hz⟩
    refine ⟨x', fun t ht ↦ ⟨(hxpos t ht).ne', (hx t ht).1, ?_⟩⟩
    obtain ⟨hz_d, hy_d⟩ := haux t ht
    have hz_eq : EqOn z' (fun s ↦ (μ + 1) * (x s) ^ μ * x' s) S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hz s hs).1 (haux s hs).1
    have hy_eq : y' t =
        ((μ + 1) * (x t) ^ μ * (x'' t + μ * (x' t) ^ 2 / x t -
          (φ₁ (x t) + φ₂ (x t) + x t / (μ + 1) * φ₁' (x t)) * x' t +
          x t / (μ + 1) * φ₁ (x t) * φ₂ (x t)) +
          φ₂ (x t) * ((μ + 1) * (x t) ^ μ * x' t - φ₁ (x t) * (x t) ^ (μ + 1))) := by
      have hd1 : HasDerivWithinAt (fun s ↦ z' s - φ₁ (x s) * (x s) ^ (μ + 1)) (y' t) S t :=
        (hz t ht).2.1
      have hd2 : HasDerivWithinAt (fun s ↦ (μ + 1) * (x s) ^ μ * x' s -
          φ₁ (x s) * (x s) ^ (μ + 1)) (y' t) S t :=
        hd1.congr (fun s hs ↦ by rw [hz_eq hs]) (by rw [hz_eq ht])
      exact (hS.uniqueDiffWithinAt ht).eq_deriv S hd2 hy_d
    have hres := (hz t ht).2.2
    rw [hy_eq, hz_eq ht] at hres
    have hpow_ne : (μ + 1) * (x t) ^ μ ≠ 0 :=
      mul_ne_zero hμ (Real.rpow_pos_of_pos (hxpos t ht) μ).ne'
    have hzero : x'' t + μ * (x' t) ^ 2 / x t -
        (φ₁ (x t) + φ₂ (x t) + x t / (μ + 1) * φ₁' (x t)) * x' t +
        x t / (μ + 1) * φ₁ (x t) * φ₂ (x t) = 0 := by
      have hfac : (μ + 1) * (x t) ^ μ * (x'' t + μ * (x' t) ^ 2 / x t -
          (φ₁ (x t) + φ₂ (x t) + x t / (μ + 1) * φ₁' (x t)) * x' t +
          x t / (μ + 1) * φ₁ (x t) * φ₂ (x t)) = 0 := by
        linear_combination hres
      exact (mul_eq_zero.mp hfac).resolve_left hpow_ne
    have h1 := hc₁ (x t) (hxpos t ht)
    have h2 := hc₂ (x t) (hxpos t ht)
    have hx''_eq : x'' t = -(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t)) := by
      linear_combination hzero + x' t * h1 - h2
    rw [← hx''_eq]
    exact (hx t ht).2
  · intro hm
    rcases hm with ⟨w', hw'⟩
    refine ⟨fun s ↦ (μ + 1) * (x s) ^ μ * w' s,
      fun s ↦ φ₂ (x s) * ((μ + 1) * (x s) ^ μ * w' s - φ₁ (x s) * (x s) ^ (μ + 1)),
      fun t ht ↦ ?_⟩
    have hw_eq : EqOn w' x' S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hw' s hs).2.1 (hx s hs).1
    have hx''_eq : x'' t = -(μ * (w' t) ^ 2 / x t + F (x t) * w' t + G (x t)) := by
      have hd := (hw' t ht).2.2.congr (fun s hs ↦ (hw_eq hs).symm) (hw_eq ht).symm
      exact (hS.uniqueDiffWithinAt ht).eq_deriv S (hx t ht).2 hd
    obtain ⟨hz_d, hy_d⟩ := haux t ht
    refine ⟨hz_d.congr_deriv (by dsimp only; rw [hw_eq ht]), ?_, by ring⟩
    have hy_d' : HasDerivWithinAt (fun s ↦ (μ + 1) * (x s) ^ μ * w' s -
        φ₁ (x s) * (x s) ^ (μ + 1)) _ S t :=
      hy_d.congr (fun s hs ↦ by rw [hw_eq hs]) (by rw [hw_eq ht])
    refine hy_d'.congr_deriv ?_
    have h1 := hc₁ (x t) (hxpos t ht)
    have h2 := hc₂ (x t) (hxpos t ht)
    have hbr : x'' t + μ * (x' t) ^ 2 / x t -
        (φ₁ (x t) + φ₂ (x t) + x t / (μ + 1) * φ₁' (x t)) * x' t +
        x t / (μ + 1) * φ₁ (x t) * φ₂ (x t) = 0 := by
      rw [hx''_eq, hw_eq ht]
      linear_combination -(x' t * h1) + h2
    rw [hbr, mul_zero, zero_add]
    dsimp only
    rw [hw_eq ht]

/-- **Complex/real odd-root parametric factorization theorem**: for `k = 2 * m + 1` (`Odd k`),
`μ = -(k - 1) / k` (`μ + 1 = 1 / k`), and functions `φ₁, φ₂ : ℝ → ℂ` satisfying the parametric
factorization conditions against real `F, G`, `(D - φ₂(x)) (D - φ₁(x)) x^(1/k) = 0` on an open
set `S` (where `x t ≠ 0` and `x^(1/k)` is `oddRoot k (x t)`) holds if and only if
`IsMixedLienardSolOn μ F G S x`. -/
theorem paramFactorization_oddRoot_iff_isMixedLienardSolOn {k : ℕ} (hk : Odd k)
    {F G : ℝ → ℝ} {φ₁ φ₁' φ₂ : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hφ₁ : ∀ u : ℝ, u ≠ 0 → HasDerivAt φ₁ (φ₁' u) u)
    (hc₁ : ∀ u : ℝ, u ≠ 0 → φ₁ u + φ₂ u + (u : ℂ) * (k : ℂ) * φ₁' u = -(F u : ℂ))
    (hc₂ : ∀ u : ℝ, u ≠ 0 → (u : ℂ) * (k : ℂ) * (φ₁ u * φ₂ u) = (G u : ℂ))
    {x : ℝ → ℝ} (hxne : ∀ t ∈ S, x t ≠ 0)
    (hx2 : ∃ x' x'' : ℝ → ℝ,
      ∀ t ∈ S, HasDerivWithinAt x (x' t) S t ∧ HasDerivWithinAt x' (x'' t) S t) :
    IsSecondOrderFactorSolOn x φ₁ φ₂ (fun t ↦ (oddRoot k (x t) : ℂ)) S ↔
      IsMixedLienardSolOn (-(((k : ℝ) - 1) / k)) F G S x := by
  set μ : ℝ := -(((k : ℝ) - 1) / k)
  have hkpos : (k : ℝ) ≠ 0 := by
    rcases hk with ⟨m, rfl⟩
    positivity
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos
  have hμ1 : μ + 1 = 1 / (k : ℝ) := by
    dsimp [μ]
    field_simp [hkpos]
    ring
  have hμ : μ + 1 ≠ 0 := by rw [hμ1]; positivity
  rcases hx2 with ⟨x', x'', hx⟩
  let w : ℝ → ℂ := fun t ↦ (oddRoot k (x t) : ℂ) / (x t : ℂ)
  have hw : ∀ t ∈ S, HasDerivWithinAt w ((μ : ℂ) * w t / (x t : ℂ) * (x' t : ℂ)) S t := by
    intro t ht
    have hxt : x t ≠ 0 := hxne t ht
    have hrd : HasDerivAt (oddRoot k) ((1 / (k : ℝ)) * (oddRoot k (x t) / x t)) (x t) :=
      hasDerivAt_oddRoot hk.pos.ne' hxt
    have hr_comp : HasDerivWithinAt (fun s ↦ oddRoot k (x s))
        ((1 / (k : ℝ)) * (oddRoot k (x t) / x t) * x' t) S t := by
      have h1 := hrd.comp_hasDerivWithinAt t (hx t ht).1
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1
    have hreal : HasDerivWithinAt (fun s ↦ oddRoot k (x s) / x s)
        (μ * (oddRoot k (x t) / x t) / x t * x' t) S t := by
      have hdiv := hr_comp.div (hx t ht).1 hxt
      refine hdiv.congr_deriv ?_
      dsimp [μ]
      field_simp [hkpos, hxt]
      ring
    have hcomplex : HasDerivWithinAt w ((μ : ℂ) * w t / (x t : ℂ) * (x' t : ℂ)) S t := by
      simpa [w, Algebra.smul_def, RCLike.algebraMap_eq_ofReal] using hreal.smul_const (1 : ℂ)
    exact hcomplex
  have haux := hasDerivWithinAt_paramFactorAux (𝕜 := ℂ) (φ₂ := φ₂) hμ hxne
    (fun t ht ↦ by
      change (oddRoot k (x t) : ℂ) = (x t : ℂ) * w t
      dsimp [w]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hxne t ht)])
    (fun t ht ↦ (hx t ht).1) (fun t ht ↦ (hx t ht).2) hw
    (fun t ht ↦ hφ₁ (x t) (hxne t ht))
  have hrc : ∀ r : ℝ, (algebraMap ℝ ℂ r) = (r : ℂ) := congrFun Complex.coe_algebraMap
  simp only [hrc] at haux
  have hw_ne : ∀ t ∈ S, w t ≠ 0 := fun t ht ↦ by
    simp only [w, ne_eq, div_eq_zero_iff, Complex.ofReal_eq_zero, not_or]
    exact ⟨(oddRoot_ne_zero_iff hk).mpr (hxne t ht), hxne t ht⟩
  have hμ_inv : ∀ u : ℂ, u / ((μ + 1 : ℝ) : ℂ) = u * (k : ℂ) := fun u ↦ by
    rw [hμ1]
    push_cast
    field_simp [hkC]
  constructor
  · rintro ⟨z', y', hz⟩
    refine ⟨x', fun t ht ↦ ⟨hxne t ht, (hx t ht).1, ?_⟩⟩
    obtain ⟨hz_d, hy_d⟩ := haux t ht
    have hz_eq : EqOn z' (fun s ↦ ((μ + 1 : ℝ) : ℂ) * w s * (x' s : ℂ)) S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hz s hs).1 (haux s hs).1
    have hy_eq : y' t =
        (((μ + 1 : ℝ) : ℂ) * w t * ((x'' t : ℂ) + (μ : ℂ) * (x' t : ℂ) ^ 2 / (x t : ℂ) -
          (φ₁ (x t) + φ₂ (x t) + (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁' (x t)) * (x' t : ℂ) +
          (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁ (x t) * φ₂ (x t)) +
          φ₂ (x t) * (((μ + 1 : ℝ) : ℂ) * w t * (x' t : ℂ) -
            φ₁ (x t) * (oddRoot k (x t) : ℂ))) := by
      have hd1 : HasDerivWithinAt (fun s ↦ z' s - φ₁ (x s) * (oddRoot k (x s) : ℂ))
          (y' t) S t := (hz t ht).2.1
      have hd2 : HasDerivWithinAt (fun s ↦ ((μ + 1 : ℝ) : ℂ) * w s * (x' s : ℂ) -
          φ₁ (x s) * (oddRoot k (x s) : ℂ)) (y' t) S t :=
        hd1.congr (fun s hs ↦ by rw [hz_eq hs]) (by rw [hz_eq ht])
      exact (hS.uniqueDiffWithinAt ht).eq_deriv S hd2 hy_d
    have hres := (hz t ht).2.2
    rw [hy_eq, hz_eq ht] at hres
    have hmul_ne : ((μ + 1 : ℝ) : ℂ) * w t ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hμ) (hw_ne t ht)
    have hzero : (x'' t : ℂ) + (μ : ℂ) * (x' t : ℂ) ^ 2 / (x t : ℂ) -
        (φ₁ (x t) + φ₂ (x t) + (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁' (x t)) * (x' t : ℂ) +
        (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁ (x t) * φ₂ (x t) = 0 := by
      have hfac : ((μ + 1 : ℝ) : ℂ) * w t * ((x'' t : ℂ) +
          (μ : ℂ) * (x' t : ℂ) ^ 2 / (x t : ℂ) -
          (φ₁ (x t) + φ₂ (x t) + (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁' (x t)) * (x' t : ℂ) +
          (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁ (x t) * φ₂ (x t)) = 0 := by
        linear_combination hres
      exact (mul_eq_zero.mp hfac).resolve_left hmul_ne
    have h1 := hc₁ (x t) (hxne t ht)
    have h2 := hc₂ (x t) (hxne t ht)
    rw [hμ_inv] at hzero
    have hC : (x'' t : ℂ) = -((μ : ℂ) * (x' t : ℂ) ^ 2 / (x t : ℂ) +
        (F (x t) : ℂ) * (x' t : ℂ) + (G (x t) : ℂ)) := by
      linear_combination hzero + (x' t : ℂ) * h1 - h2
    have hR : x'' t = -(μ * (x' t) ^ 2 / x t + F (x t) * x' t + G (x t)) := by
      apply Complex.ofReal_injective
      push_cast
      exact hC
    rw [← hR]
    exact (hx t ht).2
  · intro hm
    rcases hm with ⟨w', hw'⟩
    refine ⟨fun s ↦ ((μ + 1 : ℝ) : ℂ) * w s * (w' s : ℂ),
      fun s ↦ φ₂ (x s) * (((μ + 1 : ℝ) : ℂ) * w s * (w' s : ℂ) -
        φ₁ (x s) * (oddRoot k (x s) : ℂ)),
      fun t ht ↦ ?_⟩
    have hw_eq : EqOn w' x' S := fun s hs ↦
      (hS.uniqueDiffWithinAt hs).eq_deriv S (hw' s hs).2.1 (hx s hs).1
    have hx''_eq : x'' t = -(μ * (w' t) ^ 2 / x t + F (x t) * w' t + G (x t)) := by
      have hd := (hw' t ht).2.2.congr (fun s hs ↦ (hw_eq hs).symm) (hw_eq ht).symm
      exact (hS.uniqueDiffWithinAt ht).eq_deriv S (hx t ht).2 hd
    obtain ⟨hz_d, hy_d⟩ := haux t ht
    refine ⟨hz_d.congr_deriv (by dsimp only; rw [hw_eq ht]), ?_, by ring⟩
    have hy_d' : HasDerivWithinAt (fun s ↦ ((μ + 1 : ℝ) : ℂ) * w s * (w' s : ℂ) -
        φ₁ (x s) * (oddRoot k (x s) : ℂ)) _ S t :=
      hy_d.congr (fun s hs ↦ by rw [hw_eq hs]) (by rw [hw_eq ht])
    refine hy_d'.congr_deriv ?_
    have h1 := hc₁ (x t) (hxne t ht)
    have h2 := hc₂ (x t) (hxne t ht)
    have hbr : (x'' t : ℂ) + (μ : ℂ) * (x' t : ℂ) ^ 2 / (x t : ℂ) -
        (φ₁ (x t) + φ₂ (x t) + (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁' (x t)) * (x' t : ℂ) +
        (x t : ℂ) / ((μ + 1 : ℝ) : ℂ) * φ₁ (x t) * φ₂ (x t) = 0 := by
      rw [hμ_inv]
      have hxC : (x'' t : ℂ) = -((μ : ℂ) * (w' t : ℂ) ^ 2 / (x t : ℂ) +
          (F (x t) : ℂ) * (w' t : ℂ) + (G (x t) : ℂ)) := by
        exact_mod_cast hx''_eq
      rw [hxC, hw_eq ht]
      linear_combination -((x' t : ℂ) * h1) + h2
    rw [hbr, mul_zero, zero_add]
    dsimp only
    rw [hw_eq ht]

/-- Equivalence between the first-order parametric factor `(D - φ₁(x)) x^(μ+1) = 0` and
`x' = x / (μ + 1) * φ₁(x)` for positive `x` and `μ ≠ -1`. -/
theorem paramFirstOrder_iff {μ : ℝ} (hμ : μ + 1 ≠ 0) {φ₁ x : ℝ → ℝ} {S : Set ℝ}
    (hxpos : ∀ t ∈ S, 0 < x t) :
    IsFirstOrderFactorSolOn x φ₁ (fun t ↦ (x t) ^ (μ + 1)) S ↔
      ∃ x' : ℝ → ℝ, ∀ t ∈ S, HasDerivWithinAt x (x' t) S t ∧
        x' t = x t / (μ + 1) * φ₁ (x t) := by
  constructor
  · rintro ⟨z', hz⟩
    refine ⟨fun t ↦ x t / (μ + 1) * φ₁ (x t), fun t ht ↦ ?_⟩
    have hxt : 0 < x t := hxpos t ht
    have hinv_pow : ∀ s ∈ S, x s = ((x s) ^ (μ + 1)) ^ (1 / (μ + 1)) := fun s hs ↦ by
      rw [← Real.rpow_mul (hxpos s hs).le, mul_one_div_cancel hμ, Real.rpow_one]
    have hzp : ∀ s ∈ S, 0 < (x s) ^ (μ + 1) := fun s hs ↦
      Real.rpow_pos_of_pos (hxpos s hs) (μ + 1)
    have hcomp := (Real.hasDerivAt_rpow_const (p := 1 / (μ + 1))
      (Or.inl (hzp t ht).ne')).comp_hasDerivWithinAt t (hz t ht).1
    have hxd : HasDerivWithinAt x ((1 / (μ + 1)) * ((x t) ^ (μ + 1)) ^ (1 / (μ + 1) - 1) * z' t)
        S t :=
      hcomp.congr (fun s hs ↦ hinv_pow s hs) (hinv_pow t ht)
    refine ⟨hxd.congr_deriv ?_, rfl⟩
    have hzt : z' t = φ₁ (x t) * (x t) ^ (μ + 1) := sub_eq_zero.mp (hz t ht).2
    rw [hzt, Real.rpow_sub (hzp t ht), Real.rpow_one, ← hinv_pow t ht]
    have hzpt : (x t) ^ (μ + 1) ≠ 0 := (hzp t ht).ne'
    field_simp [hμ, hzpt]
  · rintro ⟨x', hx⟩
    refine ⟨fun t ↦ (μ + 1) * (x t) ^ μ * x' t, fun t ht ↦ ?_⟩
    have hxt : 0 < x t := hxpos t ht
    have hpow := (Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl hxt.ne')).comp_hasDerivWithinAt
      t (hx t ht).1
    refine ⟨hpow.congr_deriv (by ring_nf), ?_⟩
    dsimp only
    rw [(hx t ht).2, show x t ^ (μ + 1) = x t ^ μ * x t from by
      rw [Real.rpow_add hxt, Real.rpow_one]]
    field_simp [hμ]
    ring

/-- Any positive solution of the first-order parametric factor `(D - φ₁(x)) x^(μ+1) = 0` on an
open set `S` solves `IsMixedLienardSolOn μ F G S x` under the parametric factorization
conditions. -/
theorem isMixedLienardSolOn_of_paramFirstOrder {μ : ℝ} (hμ : μ + 1 ≠ 0)
    {F G φ₁ φ₁' φ₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hφ₁ : ∀ u > 0, HasDerivAt φ₁ (φ₁' u) u)
    (hc₁ : ∀ u > 0, φ₁ u + φ₂ u + u / (μ + 1) * φ₁' u = -F u)
    (hc₂ : ∀ u > 0, u / (μ + 1) * (φ₁ u * φ₂ u) = G u)
    {x : ℝ → ℝ} (hxpos : ∀ t ∈ S, 0 < x t)
    (h1 : IsFirstOrderFactorSolOn x φ₁ (fun t ↦ (x t) ^ (μ + 1)) S) :
    IsMixedLienardSolOn μ F G S x := by
  obtain ⟨x', hx'⟩ := (paramFirstOrder_iff hμ hxpos).mp h1
  have hx'' : ∀ t ∈ S, HasDerivWithinAt x'
      (((φ₁ (x t) + x t * φ₁' (x t)) / (μ + 1)) * x' t) S t := by
    intro t ht
    have hφ_comp : HasDerivWithinAt (fun s ↦ φ₁ (x s)) (φ₁' (x t) * x' t) S t :=
      (hφ₁ (x t) (hxpos t ht)).comp_hasDerivWithinAt t (hx' t ht).1
    have hrhs : HasDerivWithinAt (fun s ↦ x s / (μ + 1) * φ₁ (x s))
        (((x' t / (μ + 1)) * φ₁ (x t)) + (x t / (μ + 1)) * (φ₁' (x t) * x' t)) S t :=
      ((hx' t ht).1.div_const (μ + 1)).mul hφ_comp
    have hcongr : EqOn x' (fun s ↦ x s / (μ + 1) * φ₁ (x s)) S := fun s hs ↦ (hx' s hs).2
    refine (hrhs.congr hcongr (hcongr ht)).congr_deriv ?_
    ring
  exact (paramFactorization_iff_isMixedLienardSolOn hμ hS hφ₁ hc₁ hc₂ hxpos
    ⟨x', _, fun t ht ↦ ⟨(hx' t ht).1, hx'' t ht⟩⟩).mp (h1.isSecondOrderFactorSolOn φ₂)

end ParametricFactorization

/-! ### 4. Space Transformations and General Abel Equation Reduction -/

section SpaceTransformAndAbel

/-- **Real-power space transformation**: if `q > 0` solves the standard Liénard equation
`ODE.IsLienardSolOn f g S q` and `α ≠ 0`, then `x(t) = q(t)^α` solves the mixed Liénard
equation with `μ = 1 / α - 1`, `F(u) = f(u^(1/α))`, and `G(u) = α * u^(1 - 1/α) * g(u^(1/α))`. -/
theorem isMixedLienardSolOn_rpow_of_isLienardSolOn {f g : ℝ → ℝ} {S : Set ℝ} {q : ℝ → ℝ}
    {α : ℝ} (hα : α ≠ 0) (hqpos : ∀ t ∈ S, 0 < q t) (hq : ODE.IsLienardSolOn f g S q) :
    IsMixedLienardSolOn (1 / α - 1)
      (fun u ↦ f (u ^ (1 / α)))
      (fun u ↦ α * u ^ (1 - 1 / α) * g (u ^ (1 / α))) S (fun t ↦ (q t) ^ α) := by
  rcases hq with ⟨q', hq', hq''⟩
  refine ⟨fun t ↦ α * (q t) ^ (α - 1) * q' t, fun t ht ↦ ?_⟩
  have hqt : 0 < q t := hqpos t ht
  have hxpos : 0 < (q t) ^ α := Real.rpow_pos_of_pos hqt α
  have hqx : ((q t) ^ α) ^ (1 / α) = q t := by
    rw [← Real.rpow_mul hqt.le, mul_one_div_cancel hα, Real.rpow_one]
  refine ⟨hxpos.ne', ?_, ?_⟩
  · have hr := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hqt.ne')).comp_hasDerivWithinAt t
      (hq' t ht)
    exact hr.congr_deriv (by ring)
  · have hpow_d : HasDerivWithinAt (fun s ↦ (q s) ^ (α - 1))
        ((α - 1) * (q t) ^ (α - 2) * q' t) S t := by
      have hr := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hqt.ne')).comp_hasDerivWithinAt
        t (hq' t ht)
      refine hr.congr_deriv ?_
      rw [show α - 1 - 1 = α - 2 by ring]
    have hprod := ((hpow_d.const_mul α).mul (hq'' t ht))
    refine hprod.congr_deriv ?_
    dsimp only
    rw [hqx]
    have h1 : (q t) ^ (α - 1) = (q t) ^ α / q t := by
      rw [Real.rpow_sub hqt, Real.rpow_one]
    have h2 : (q t) ^ (α - 2) = (q t) ^ α / (q t) ^ 2 := by
      rw [Real.rpow_sub hqt, Real.rpow_two]
    have h3 : ((q t) ^ α) ^ (1 - 1 / α) = (q t) ^ (α - 1) := by
      rw [← Real.rpow_mul hqt.le, show α * (1 - 1 / α) = α - 1 by field_simp [hα]]
    rw [h3, h1, h2]
    field_simp [hα, hqt.ne', hxpos.ne']
    ring

/-- **Odd-integer power space transformation**: if `q(t) ≠ 0` solves `ODE.IsLienardSolOn f g S q`
and `k` is odd (`k = 2 * m + 1`), then `x(t) = (q t)^k` solves the mixed Liénard equation on `S`
with `μ = -(k - 1) / k`, `F(u) = f(oddRoot k u)`, and
`G(u) = k * (oddRoot k u)^(k - 1) * g(oddRoot k u)`. -/
theorem isMixedLienardSolOn_oddPow_of_isLienardSolOn {f g : ℝ → ℝ} {S : Set ℝ} {q : ℝ → ℝ}
    {k : ℕ} (hk : Odd k) (hqne : ∀ t ∈ S, q t ≠ 0) (hq : ODE.IsLienardSolOn f g S q) :
    IsMixedLienardSolOn (-(((k : ℝ) - 1) / k))
      (fun u ↦ f (oddRoot k u))
      (fun u ↦ (k : ℝ) * (oddRoot k u) ^ (k - 1) * g (oddRoot k u))
      S (fun t ↦ (q t) ^ k) := by
  rcases hk with ⟨m, rfl⟩
  have hk_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hkpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rcases hq with ⟨q', hq', hq''⟩
  refine ⟨fun t ↦ ((2 * m + 1 : ℕ) : ℝ) * (q t) ^ (2 * m) * q' t, fun t ht ↦ ?_⟩
  have hqt : q t ≠ 0 := hqne t ht
  have hxne : (q t) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hqt
  refine ⟨hxne, ?_, ?_⟩
  · have hr := ((hasDerivAt_pow (2 * m + 1) (q t)).comp_hasDerivWithinAt t (hq' t ht))
    refine hr.congr_deriv ?_
    simp only [Nat.add_one_sub_one]
  · have hpow_d : HasDerivWithinAt (fun s ↦ (q s) ^ (2 * m))
        ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * q' t) S t := by
      have hr := ((hasDerivAt_pow (2 * m) (q t)).comp_hasDerivWithinAt t (hq' t ht))
      refine hr.congr_deriv ?_
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    have hprod := (hpow_d.const_mul ((2 * m + 1 : ℕ) : ℝ)).mul (hq'' t ht)
    refine hprod.congr_deriv ?_
    dsimp only
    rw [oddRoot_pow_self hk_odd]
    simp only [Nat.add_one_sub_one]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, pow_zero, pow_one, mul_one,
        zero_mul]
      ring
    | succ m' =>
      have hq_split : q t ^ (2 * (m' + 1)) = q t ^ (2 * (m' + 1) - 1) * q t := by
        rw [← pow_succ, show 2 * (m' + 1) - 1 + 1 = 2 * (m' + 1) by omega]
      have hx_split : q t ^ (2 * (m' + 1) + 1) = q t ^ (2 * (m' + 1)) * q t := pow_succ _ _
      rw [hx_split, hq_split]
      field_simp [hkpos, hqt]
      push_cast
      ring

/-- Space transformation between `IsGambierSolOn` (`σ = 0`, constant `a, b, c`) and a linear
parametric factorization `(D - φ₂(x)) (D - φ₁(x)) x^(1/n) = 0`. -/
theorem isGambierSolOn_const_zero_of_paramFactor {n a₀ b₀ c₀ β δ : ℝ} (hn : n ≠ 0)
    (hb : β + δ = b₀) (hc : β * δ = -c₀)
    {S : Set ℝ} (hS : IsOpen S) {x : ℝ → ℝ} (hxpos : ∀ t ∈ S, 0 < x t)
    (hx2 : ∃ x' x'' : ℝ → ℝ,
      ∀ t ∈ S, HasDerivWithinAt x (x' t) S t ∧ HasDerivWithinAt x' (x'' t) S t)
    (hfac : IsSecondOrderFactorSolOn x (fun u ↦ a₀ / n * u + β) (fun u ↦ a₀ / n * u + δ)
      (fun t ↦ (x t) ^ (1 / n)) S) :
    IsGambierSolOn n (fun _ ↦ a₀) (fun _ ↦ b₀) (fun _ ↦ c₀) 0 S x := by
  have hμ1 : (-((n - 1) / n)) + 1 = 1 / n := by field_simp [hn]; ring
  have hμne : (-((n - 1) / n)) + 1 ≠ 0 := by rw [hμ1]; exact one_div_ne_zero hn
  have hderiv : ∀ u > 0, HasDerivAt (fun v ↦ a₀ / n * v + β) (a₀ / n) u := fun u _ ↦ by
    have h1 := ((hasDerivAt_id u).const_mul (a₀ / n)).add_const β
    exact h1.congr_deriv (by ring)
  have hmixed : IsMixedLienardSolOn (-((n - 1) / n))
      (fun u ↦ -((n + 2) / n * a₀ * u + b₀))
      (fun u ↦ a₀ ^ 2 / n * u ^ 3 + a₀ * b₀ * u ^ 2 - c₀ * n * u) S x := by
    refine (paramFactorization_iff_isMixedLienardSolOn
      (φ₁ := fun u ↦ a₀ / n * u + β) (φ₁' := fun _ ↦ a₀ / n)
      (φ₂ := fun u ↦ a₀ / n * u + δ) hμne hS hderiv
      (fun u _ ↦ ?_) (fun u _ ↦ ?_) hxpos hx2).mp ?_
    · rw [hμ1, ← hb]; field_simp [hn]; ring
    · have hc' : c₀ = -(β * δ) := by linarith
      rw [hμ1, ← hb, hc']; field_simp [hn]; ring
    · simpa [hμ1] using hfac
  refine (isGambierSolOn_const_iff_isMixedLienardSolOn hn hS).mpr ?_
  exact hmixed.congr_coeffs (fun t _ ↦ by ring) (fun t _ ↦ by ring)

/-- **Abel transformation**: `w(u) = -u^(μ+1) * φ₁(u) / (μ + 1)`. -/
def abelTransform (μ : ℝ) (φ₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(u ^ (μ + 1) * φ₁ u / (μ + 1))

/-- Defining equality for `abelTransform`. -/
theorem abelTransform_def (μ : ℝ) (φ₁ : ℝ → ℝ) :
    abelTransform μ φ₁ = fun u ↦ -(u ^ (μ + 1) * φ₁ u / (μ + 1)) := by rfl

/-- Evaluation lemma for `abelTransform`. -/
@[simp, grind =]
theorem abelTransform_apply (μ : ℝ) (φ₁ : ℝ → ℝ) (u : ℝ) :
    abelTransform μ φ₁ u = -(u ^ (μ + 1) * φ₁ u / (μ + 1)) := by rfl

/-- **General Abel equation reduction**: under the parametric factorization conditions
`φ₁ + φ₂ + u / (μ + 1) * φ₁' = -F` and `φ₁ * φ₂ = (μ + 1) * G / u` at `u > 0` (`μ + 1 ≠ 0`),
`w = abelTransform μ φ₁` is differentiable at `u` with derivative `w'` satisfying
`w(u) * w' = F(u) * u^μ * w(u) - G(u) * u^(2μ)`. -/
theorem abelEq_of_paramFactorConditions {μ u : ℝ} (hμ : μ + 1 ≠ 0) (hu : 0 < u)
    {F G φ₁ φ₂ : ℝ → ℝ} {φ₁' : ℝ}
    (hφ₁ : HasDerivAt φ₁ φ₁' u)
    (hc₁ : φ₁ u + φ₂ u + u / (μ + 1) * φ₁' = -F u)
    (hc₂ : u / (μ + 1) * (φ₁ u * φ₂ u) = G u) :
    ∃ w' : ℝ, HasDerivAt (abelTransform μ φ₁) w' u ∧
      abelTransform μ φ₁ u * w' = F u * u ^ μ * abelTransform μ φ₁ u - G u * u ^ (2 * μ) := by
  have hpow : HasDerivAt (fun v : ℝ ↦ v ^ (μ + 1)) ((μ + 1) * u ^ μ) u := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl hu.ne')
  have hmul : HasDerivAt (fun v ↦ v ^ (μ + 1) * φ₁ v)
      ((μ + 1) * u ^ μ * φ₁ u + u ^ (μ + 1) * φ₁') u := hpow.mul hφ₁
  have hw : HasDerivAt (abelTransform μ φ₁)
      (-(((μ + 1) * u ^ μ * φ₁ u + u ^ (μ + 1) * φ₁') / (μ + 1))) u := by
    rw [abelTransform_def]
    exact (hmul.div_const (μ + 1)).neg
  refine ⟨_, hw, ?_⟩
  have hpow1 : u ^ (μ + 1) = u ^ μ * u := by rw [Real.rpow_add hu, Real.rpow_one]
  have hpow2 : u ^ (2 * μ) = u ^ μ * u ^ μ := by
    rw [show 2 * μ = μ + μ by ring, Real.rpow_add hu]
  rw [abelTransform_apply, hpow1, hpow2]
  have h1 : φ₁ u * (φ₁ u + u / (μ + 1) * φ₁') = -F u * φ₁ u - (μ + 1) * G u / u := by
    have h2 : φ₁ u * φ₂ u = (μ + 1) * G u / u := by
      rw [← hc₂]
      field_simp [hμ, hu.ne']
    linear_combination φ₁ u * hc₁ - h2
  have hexpand : -(u ^ μ * u * φ₁ u / (μ + 1)) *
      (-(((μ + 1) * u ^ μ * φ₁ u + u ^ μ * u * φ₁') / (μ + 1))) =
      u ^ μ * u ^ μ * u / (μ + 1) * (φ₁ u * (φ₁ u + u / (μ + 1) * φ₁')) := by
    field_simp [hμ, hu.ne']
  rw [hexpand, h1]
  field_simp [hμ, hu.ne']

/-- Converse recovery of parametric factorization conditions from a nonvanishing solution `w` of
Abel's equation `w * w' = F(u) * u^μ * w - G(u) * u^(2μ)`. -/
theorem paramFactorConditions_of_abelEq {μ u : ℝ} (hμ : μ + 1 ≠ 0) (hu : 0 < u)
    {F G w : ℝ → ℝ} {w' : ℝ} (hw_ne : w u ≠ 0) (hw : HasDerivAt w w' u)
    (habel : w u * w' = F u * u ^ μ * w u - G u * u ^ (2 * μ)) :
    let φ₁ : ℝ → ℝ := fun v ↦ -(μ + 1) * v ^ (-(μ + 1)) * w v
    let φ₂ : ℝ → ℝ := fun v ↦ (μ + 1) * G v / (v * φ₁ v)
    ∃ φ₁' : ℝ, HasDerivAt φ₁ φ₁' u ∧
      φ₁ u + φ₂ u + u / (μ + 1) * φ₁' = -F u ∧
      u / (μ + 1) * (φ₁ u * φ₂ u) = G u := by
  intro φ₁ φ₂
  have hpow : HasDerivAt (fun v : ℝ ↦ v ^ (-(μ + 1)))
      (-(μ + 1) * u ^ (-(μ + 1) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hφ₁ : HasDerivAt φ₁
      (-(μ + 1) * (-(μ + 1) * u ^ (-(μ + 1) - 1) * w u + u ^ (-(μ + 1)) * w')) u := by
    have h := (hpow.const_mul (-(μ + 1))).mul hw
    refine h.congr_deriv ?_
    ring
  refine ⟨_, hφ₁, ?_, ?_⟩
  · have hpow_neg : u ^ (-(μ + 1) - 1) = u ^ (-(μ + 1)) / u := by
      rw [Real.rpow_sub hu, Real.rpow_one]
    have hpow_2mu : u ^ (2 * μ) = u ^ μ * u ^ μ := by
      rw [show 2 * μ = μ + μ by ring, Real.rpow_add hu]
    have hrpow_inv : u ^ (-(μ + 1)) = (u * u ^ μ)⁻¹ := by
      rw [Real.rpow_neg hu.le, Real.rpow_add hu, Real.rpow_one, mul_comm]
    have hw'_eq : w' = F u * u ^ μ - G u * u ^ (2 * μ) / w u := by
      field_simp [hw_ne]
      linarith [habel]
    dsimp [φ₂, φ₁]
    rw [hpow_neg, hw'_eq, hrpow_inv, hpow_2mu]
    field_simp [hμ, hu.ne', hw_ne, (Real.rpow_pos_of_pos hu μ).ne']
    ring
  · have hφ₁_ne : φ₁ u ≠ 0 := by
      dsimp [φ₁]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hμ) (Real.rpow_pos_of_pos hu _).ne') hw_ne
    dsimp [φ₂]
    field_simp [hμ, hu.ne', hφ₁_ne]

/-- At `μ = 0`, the second-order parametric factorization
`(D - φ₂(x)) (D - φ₁(x)) x^(0+1) = 0` coincides definitionally with the standard factorization
`(D - φ₂(x)) (D - φ₁(x)) x = 0`. -/
theorem paramFactorization_zero_iff_stdFactorization (φ₁ φ₂ : ℝ → ℝ) (S : Set ℝ) (x : ℝ → ℝ) :
    IsSecondOrderFactorSolOn x φ₁ φ₂ (fun t ↦ (x t) ^ ((0 : ℝ) + 1)) S ↔
      IsSecondOrderFactorSolOn x φ₁ φ₂ x S := by
  have heq : (fun t ↦ (x t) ^ ((0 : ℝ) + 1)) = x := funext fun t ↦ by
    rw [zero_add, Real.rpow_one]
  rw [heq]

/-- Limit reduction as `μ → 0`: at any `x > 0`, the expanded parametric differential expression
converges to the expanded standard factorization expression. -/
theorem tendsto_paramFactor_expansion_zero {x x' x'' φ₁ φ₁' φ₂ : ℝ} (hx : 0 < x) :
    Tendsto
      (fun μ : ℝ ↦
        (μ + 1) * x ^ μ *
          (x'' + μ * x' ^ 2 / x - (φ₁ + φ₂ + x / (μ + 1) * φ₁') * x' +
            x / (μ + 1) * φ₁ * φ₂))
      (𝓝 0) (𝓝 (x'' - (φ₁ + φ₂ + x * φ₁') * x' + x * φ₁ * φ₂)) := by
  have hc : ContinuousAt
      (fun μ : ℝ ↦
        (μ + 1) * x ^ μ *
          (x'' + μ * x' ^ 2 / x - (φ₁ + φ₂ + x / (μ + 1) * φ₁') * x' +
            x / (μ + 1) * φ₁ * φ₂)) 0 := by
    have hpow : ContinuousAt (fun μ : ℝ ↦ x ^ μ) 0 :=
      Real.continuousAt_const_rpow (a := x) (b := (0 : ℝ)) hx.ne'
    have hdiv : ContinuousAt (fun μ : ℝ ↦ x / (μ + 1)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    exact ((continuousAt_id.add continuousAt_const).mul hpow).mul
      ((((continuousAt_const.add ((continuousAt_id.mul continuousAt_const).div_const x)).sub
        ((continuousAt_const.add (hdiv.mul continuousAt_const)).mul continuousAt_const)).add
        ((hdiv.mul continuousAt_const).mul continuousAt_const)))
  simpa using hc.tendsto

/-- Elimination identity for the parametric factorization conditions: solving for `φ₂` from
`φ₁ + φ₂ + u / (μ + 1) * φ₁' = -F` and substituting into `u / (μ + 1) * (φ₁ * φ₂) = G`
gives `-F(u) * φ₁ - φ₁ * (φ₁ + u / (μ + 1) * φ₁') = (μ + 1) * G(u) / u`. -/
theorem paramFactor_abelElim_eq {μ u : ℝ} (hμ : μ + 1 ≠ 0) (hu : u ≠ 0)
    {F G φ₁ φ₂ : ℝ → ℝ} {φ₁' : ℝ}
    (hc₁ : φ₁ u + φ₂ u + u / (μ + 1) * φ₁' = -F u)
    (hc₂ : u / (μ + 1) * (φ₁ u * φ₂ u) = G u) :
    -F u * φ₁ u - φ₁ u * (φ₁ u + u / (μ + 1) * φ₁') = (μ + 1) * G u / u := by
  have h1 : φ₂ u = -F u - (φ₁ u + u / (μ + 1) * φ₁') := by linarith
  have h2 : φ₁ u * φ₂ u = (μ + 1) * G u / u := by
    rw [← hc₂]
    field_simp [hμ, hu]
  rw [h1] at h2
  linarith

end SpaceTransformAndAbel

end Papers.arxiv_2310_19209

end

