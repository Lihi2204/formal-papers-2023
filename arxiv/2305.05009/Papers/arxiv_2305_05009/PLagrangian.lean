module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jong Gwang Kim, "A New Lagrangian-Based
   First-Order Method for Nonconvex Constrained Optimization", arXiv:2305.05009,
   https://arxiv.org/abs/2305.05009. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proximal-Perturbed Lagrangian and KKT Conditions

Formalization of Sections 1 and 2 of Jong Gwang Kim, *A New Lagrangian-Based First-Order Method for
Nonconvex Constrained Optimization* (`arXiv:2305.05009`): the constrained optimization problem,
Karush–Kuhn–Tucker (KKT) stationarity with normal-cone and projection characterizations, the
perturbation reformulation, the Proximal-Perturbed Lagrangian (`pLagrangian`), its reduced form
(`reducedPLagrangian`) after exact minimization in `z` (`zHat`), exact maximization in `λ`
(`lambdaHat`), and partial gradient formulas.

## Main declarations

- `Papers.«arxiv-2305.05009».IsKKTPoint`,
  `Papers.«arxiv-2305.05009».isKKTPoint_iff_mem_add_normalCone`,
  `Papers.«arxiv-2305.05009».isKKTPoint_iff_metricProj`:
  KKT conditions for `\min \{f(x) \mid c(x) = 0,\, x \in X\}` and equivalence with projected
  stationarity.
- `Papers.«arxiv-2305.05009».extendedFeasible_iff`,
  `Papers.«arxiv-2305.05009».extended_isMinOn_iff`:
  equivalence between the original problem and the perturbation reformulation with `z = 0`.
- `Papers.«arxiv-2305.05009».rhoParam`, `Papers.«arxiv-2305.05009».pLagrangian`,
  `Papers.«arxiv-2305.05009».zHat`, `Papers.«arxiv-2305.05009».reducedPLagrangian`,
  `Papers.«arxiv-2305.05009».lambdaHat`: the Proximal-Perturbed Lagrangian and its closed-form
  partial optimizers.
- `Papers.«arxiv-2305.05009».isMinOn_pLagrangian_z`,
  `Papers.«arxiv-2305.05009».pLagrangian_zHat_eq_reducedPLagrangian`,
  `Papers.«arxiv-2305.05009».isMaxOn_reducedPLagrangian_lam`,
  `Papers.«arxiv-2305.05009».gradient_pLagrangian_x`,
  `Papers.«arxiv-2305.05009».gradient_pLagrangian_mu_at_zHat`.

## Source correspondence

- `\label{eq:op}` and `\label{eq:def_FOC}`: `IsKKTPoint`, `isKKTPoint_iff_mem_add_normalCone`,
  `isKKTPoint_iff_metricProj`.
- `\label{eq:ep}`: `extendedFeasible_iff`, `extended_isMinOn_iff`.
- `\label{eq:modified_AL}`: `pLagrangian`.
- `\label{eq:reducedAL}`: `zHat`, `isMinOn_pLagrangian_z`, `reducedPLagrangian`,
  `pLagrangian_zHat_eq_reducedPLagrangian`.
- `\label{eq:property_lambda}`: `lambdaHat`, `isMaxOn_reducedPLagrangian_lam`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_05009

/-! ### 1. Problem Formulation, KKT Conditions, and Perturbation Reformulation -/

section PerturbationFormulation

/-- Equivalence between the extended perturbation constraints `(x ∈ X, c(x) = z, z = 0)` and
the original feasible constraints `(x ∈ X, c(x) = 0, z = 0)`. -/
theorem extendedFeasible_iff {E F : Type*} [Zero F] (X : Set E) (c : E → F) (x : E) (z : F) :
    (x ∈ X ∧ c x = z ∧ z = 0) ↔ (x ∈ X ∧ c x = 0 ∧ z = 0) :=
  ⟨fun ⟨hx, hcx, hz⟩ ↦ ⟨hx, hcx.trans hz, hz⟩, fun ⟨hx, hcx, hz⟩ ↦ ⟨hx, hcx.trans hz.symm, hz⟩⟩

/-- Equivalence of feasible minimizers between the extended perturbation formulation and the
original constrained problem. -/
theorem extended_isMinOn_iff {E F : Type*} [Zero F] (X : Set E) (f : E → ℝ) (c : E → F)
    (xStar : E) (zStar : F) :
    ((xStar ∈ X ∧ c xStar = zStar ∧ zStar = 0) ∧
        IsMinOn (fun p : E × F ↦ f p.1) {p | p.1 ∈ X ∧ c p.1 = p.2 ∧ p.2 = 0} (xStar, zStar)) ↔
      ((xStar ∈ X ∧ c xStar = 0) ∧ zStar = 0 ∧ IsMinOn f {x | x ∈ X ∧ c x = 0} xStar) := by
  refine ⟨fun ⟨⟨hx, hcx, hz⟩, hmin⟩ ↦ ⟨⟨hx, hcx.trans hz⟩, hz, fun y hy ↦ ?_⟩,
    fun ⟨⟨hx, hcx⟩, hz, hmin⟩ ↦ ⟨⟨hx, hcx.trans hz.symm, hz⟩, fun p hp ↦ ?_⟩⟩
  · exact hmin (show (y, (0 : F)) ∈ {p : E × F | p.1 ∈ X ∧ c p.1 = p.2 ∧ p.2 = 0}
      from ⟨hy.1, hy.2, rfl⟩)
  · exact hmin ⟨hp.1, hp.2.1.trans hp.2.2⟩

end PerturbationFormulation

section ProblemAndKKT

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Karush–Kuhn–Tucker (KKT) condition for `min {f(x) | c(x) = 0, x ∈ X}`:
`c(x⋆) = 0` and `-(∇f(x⋆) + (Dc(x⋆))^* λ⋆) ∈ N_X(x⋆)`. -/
noncomputable def IsKKTPoint (X : Set E) (f : E → ℝ) (c : E → F)
    (xStar : E) (lamStar : F) : Prop :=
  c xStar = 0 ∧
    -(gradient f xStar + (fderiv ℝ c xStar).adjoint lamStar) ∈ Optimization.normalCone X xStar

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def (X : Set E) (f : E → ℝ) (c : E → F) (xStar : E) (lamStar : F) :
    IsKKTPoint X f c xStar lamStar = (c xStar = 0 ∧
      -(gradient f xStar + (fderiv ℝ c xStar).adjoint lamStar) ∈
        Optimization.normalCone X xStar) := rfl

@[simp, grind =]
theorem isKKTPoint_iff (X : Set E) (f : E → ℝ) (c : E → F) (xStar : E) (lamStar : F) :
    IsKKTPoint X f c xStar lamStar ↔ c xStar = 0 ∧
      -(gradient f xStar + (fderiv ℝ c xStar).adjoint lamStar) ∈
        Optimization.normalCone X xStar := Iff.rfl

/-- Any KKT point belongs to the constraint set `X`. -/
theorem IsKKTPoint.mem {X : Set E} {f : E → ℝ} {c : E → F} {xStar : E} {lamStar : F}
    (h : IsKKTPoint X f c xStar lamStar) : xStar ∈ X := h.2.1

/-- Any KKT point satisfies `c(x⋆) = 0`. -/
theorem IsKKTPoint.feasible {X : Set E} {f : E → ℝ} {c : E → F} {xStar : E} {lamStar : F}
    (h : IsKKTPoint X f c xStar lamStar) : c xStar = 0 := h.1

/-- Equivalence with the additive inclusion `0 ∈ {∇f(x⋆) + (Dc(x⋆))^* λ⋆} + N_X(x⋆)`. -/
theorem isKKTPoint_iff_mem_add_normalCone (X : Set E) (f : E → ℝ) (c : E → F)
    (xStar : E) (lamStar : F) :
    IsKKTPoint X f c xStar lamStar ↔ c xStar = 0 ∧
      (0 : E) ∈ (fun v ↦ gradient f xStar + (fderiv ℝ c xStar).adjoint lamStar + v) ''
        Optimization.normalCone X xStar := by
  rw [isKKTPoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h, add_neg_cancel _⟩, ?_⟩
  rintro ⟨v, hv, heq⟩
  have hv_eq : v = -(gradient f xStar + (fderiv ℝ c xStar).adjoint lamStar) :=
    eq_neg_of_add_eq_zero_right heq
  rwa [← hv_eq]

end ProblemAndKKT

/-! ### 2. Proximal-Perturbed Lagrangian and Exact Partial Optimizers -/

section RhoParam

/-- Auxiliary parameter `ρ := α / (1 + α * β)` appearing in the reduced P-Lagrangian and
dual updates. -/
noncomputable def rhoParam (α β : ℝ) : ℝ := α / (1 + α * β)

/-- Definitional unfolding of `rhoParam`. -/
theorem rhoParam_def (α β : ℝ) : rhoParam α β = α / (1 + α * β) := rfl

/-- Positivity of `rhoParam α β` for `0 < α` and `0 ≤ β`. -/
theorem rhoParam_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : 0 < rhoParam α β :=
  div_pos hα (by positivity)

/-- Upper bound `rhoParam α β < β⁻¹` for `0 < α` and `0 < β`. -/
theorem rhoParam_lt_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : rhoParam α β < β⁻¹ := by
  rw [rhoParam_def, div_lt_iff₀ (by positivity)]
  calc
    α < α + β⁻¹ := lt_add_of_pos_right α (inv_pos.mpr hβ)
    _ = β⁻¹ * (1 + α * β) := by field_simp [hβ.ne']; ring

/-- Reciprocal identity `(rhoParam α β)⁻¹ = α⁻¹ + β` for `0 < α` and `0 ≤ β`. -/
theorem inv_rhoParam_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (rhoParam α β)⁻¹ = α⁻¹ + β := by
  rw [rhoParam_def, inv_div]
  field_simp [hα.ne']

end RhoParam

section PLagrangianDefs

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Proximal-Perturbed Lagrangian (P-Lagrangian):
`L_β(x, z, λ, μ) = f(x) + ⟪λ, c(x) - z⟫ + ⟪μ, z⟫ + (α / 2) * ‖z‖ ^ 2 - (β / 2) * ‖λ - μ‖ ^ 2`. -/
noncomputable def pLagrangian (f : E → ℝ) (c : E → F) (α β : ℝ) (x : E) (z lam mu : F) : ℝ :=
  f x + ⟪lam, c x - z⟫_ℝ + ⟪mu, z⟫_ℝ + (α / 2) * ‖z‖ ^ 2 - (β / 2) * ‖lam - mu‖ ^ 2

/-- Definitional unfolding of `pLagrangian`. -/
theorem pLagrangian_def (f : E → ℝ) (c : E → F) (α β : ℝ) (x : E) (z lam mu : F) :
    pLagrangian f c α β x z lam mu =
      f x + ⟪lam, c x - z⟫_ℝ + ⟪mu, z⟫_ℝ + (α / 2) * ‖z‖ ^ 2 - (β / 2) * ‖lam - mu‖ ^ 2 := rfl

/-- Unique `z`-minimizer `ẑ(λ, μ) = α⁻¹ • (λ - μ)` of `pLagrangian` for fixed `(x, λ, μ)`. -/
noncomputable def zHat (α : ℝ) (lam mu : F) : F := α⁻¹ • (lam - mu)

/-- Definitional unfolding of `zHat`. -/
theorem zHat_def (α : ℝ) (lam mu : F) : zHat α lam mu = α⁻¹ • (lam - mu) := rfl

/-- Reduced P-Lagrangian obtained by substituting `z = ẑ(λ, μ)`:
`f(x) + ⟪λ, c(x)⟫ - (1 / (2 * ρ)) * ‖λ - μ‖ ^ 2`. -/
noncomputable def reducedPLagrangian (f : E → ℝ) (c : E → F) (α β : ℝ)
    (x : E) (lam mu : F) : ℝ :=
  f x + ⟪lam, c x⟫_ℝ - (1 / (2 * rhoParam α β)) * ‖lam - mu‖ ^ 2

/-- Definitional unfolding of `reducedPLagrangian`. -/
theorem reducedPLagrangian_def (f : E → ℝ) (c : E → F) (α β : ℝ) (x : E) (lam mu : F) :
    reducedPLagrangian f c α β x lam mu =
      f x + ⟪lam, c x⟫_ℝ - (1 / (2 * rhoParam α β)) * ‖lam - mu‖ ^ 2 := rfl

/-- Unique `λ`-maximizer `λ̂(x, μ) = μ + ρ • c(x)` of `reducedPLagrangian` for fixed `(x, μ)`. -/
noncomputable def lambdaHat (c : E → F) (α β : ℝ) (x : E) (mu : F) : F :=
  mu + rhoParam α β • c x

/-- Definitional unfolding of `lambdaHat`. -/
theorem lambdaHat_def (c : E → F) (α β : ℝ) (x : E) (mu : F) :
    lambdaHat c α β x mu = mu + rhoParam α β • c x := rfl

/-- Exact quadratic completion in `z` around `ẑ(λ, μ)`:
`L_β(x, z, λ, μ) - L_β(x, ẑ(λ, μ), λ, μ) = (α / 2) * ‖z - ẑ(λ, μ)‖ ^ 2`. -/
theorem pLagrangian_sub_zHat (f : E → ℝ) (c : E → F) {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (x : E) (z lam mu : F) :
    pLagrangian f c α β x z lam mu - pLagrangian f c α β x (zHat α lam mu) lam mu =
      (α / 2) * ‖z - zHat α lam mu‖ ^ 2 := by
  have hnorm : ‖z - zHat α lam mu‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * α⁻¹ * ⟪lam - mu, z⟫_ℝ + α⁻¹ ^ 2 * ‖lam - mu‖ ^ 2 := by
    rw [norm_sub_sq_real, zHat_def, real_inner_smul_right, real_inner_comm z (lam - mu),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hzhat : ‖zHat α lam mu‖ ^ 2 = α⁻¹ ^ 2 * ‖lam - mu‖ ^ 2 := by
    rw [zHat_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner_zhat : ⟪lam, c x - zHat α lam mu⟫_ℝ + ⟪mu, zHat α lam mu⟫_ℝ =
      ⟪lam, c x⟫_ℝ - α⁻¹ * ‖lam - mu‖ ^ 2 := by
    rw [inner_sub_right, zHat_def, real_inner_smul_right, real_inner_smul_right]
    have hsplit : α⁻¹ * ⟪lam, lam - mu⟫_ℝ - α⁻¹ * ⟪mu, lam - mu⟫_ℝ =
        α⁻¹ * ‖lam - mu‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hinner_z : ⟪lam, c x - z⟫_ℝ + ⟪mu, z⟫_ℝ = ⟪lam, c x⟫_ℝ - ⟪lam - mu, z⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [pLagrangian_def, pLagrangian_def]
  have h1 : f x + ⟪lam, c x - z⟫_ℝ + ⟪mu, z⟫_ℝ = f x + (⟪lam, c x - z⟫_ℝ + ⟪mu, z⟫_ℝ) := by ring
  have h2 : f x + ⟪lam, c x - zHat α lam mu⟫_ℝ + ⟪mu, zHat α lam mu⟫_ℝ =
      f x + (⟪lam, c x - zHat α lam mu⟫_ℝ + ⟪mu, zHat α lam mu⟫_ℝ) := by ring
  rw [h1, h2, hinner_z, hinner_zhat, hzhat, hnorm]
  field_simp [hα]
  ring

/-- Substitution identity for `z = ẑ(λ, μ)` yielding the reduced P-Lagrangian:
`L_β(x, ẑ(λ, μ), λ, μ) = reducedPLagrangian f c α β x lam mu`. -/
theorem pLagrangian_zHat_eq_reducedPLagrangian (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (lam mu : F) :
    pLagrangian f c α β x (zHat α lam mu) lam mu = reducedPLagrangian f c α β x lam mu := by
  have hzhat : ‖zHat α lam mu‖ ^ 2 = α⁻¹ ^ 2 * ‖lam - mu‖ ^ 2 := by
    rw [zHat_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner_zhat : ⟪lam, c x - zHat α lam mu⟫_ℝ + ⟪mu, zHat α lam mu⟫_ℝ =
      ⟪lam, c x⟫_ℝ - α⁻¹ * ‖lam - mu‖ ^ 2 := by
    rw [inner_sub_right, zHat_def, real_inner_smul_right, real_inner_smul_right]
    have hsplit : α⁻¹ * ⟪lam, lam - mu⟫_ℝ - α⁻¹ * ⟪mu, lam - mu⟫_ℝ =
        α⁻¹ * ‖lam - mu‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hrho := inv_rhoParam_eq hα hβ
  rw [pLagrangian_def, reducedPLagrangian_def]
  have h1 : f x + ⟪lam, c x - zHat α lam mu⟫_ℝ + ⟪mu, zHat α lam mu⟫_ℝ =
      f x + (⟪lam, c x - zHat α lam mu⟫_ℝ + ⟪mu, zHat α lam mu⟫_ℝ) := by ring
  rw [h1, hinner_zhat, hzhat]
  have hcoef : α⁻¹ * ‖lam - mu‖ ^ 2 - (α / 2) * (α⁻¹ ^ 2 * ‖lam - mu‖ ^ 2) +
      (β / 2) * ‖lam - mu‖ ^ 2 = (1 / (2 * rhoParam α β)) * ‖lam - mu‖ ^ 2 := by
    have hinv : 1 / (2 * rhoParam α β) = (α⁻¹ + β) / 2 := by
      rw [one_div, mul_inv, ← hrho]; ring
    rw [hinv]
    field_simp [hα.ne']
    ring
  linarith

/-- Global optimality of `ẑ(λ, μ)` for `z ↦ L_β(x, z, λ, μ)` when `0 < α`. -/
theorem isMinOn_pLagrangian_z (f : E → ℝ) (c : E → F) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (x : E) (lam mu : F) :
    IsMinOn (fun z ↦ pLagrangian f c α β x z lam mu) Set.univ (zHat α lam mu) := fun z _ ↦
  sub_nonneg.mp <| (pLagrangian_sub_zHat f c hα.ne' β x z lam mu).symm ▸
    mul_nonneg (half_pos hα).le (sq_nonneg _)

/-- Uniqueness of the `z`-minimizer `ẑ(λ, μ)` of `pLagrangian` when `0 < α`. -/
theorem pLagrangian_eq_zHat_iff (f : E → ℝ) (c : E → F) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (x : E) (z lam mu : F) :
    pLagrangian f c α β x z lam mu = pLagrangian f c α β x (zHat α lam mu) lam mu ↔
      z = zHat α lam mu := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsub := pLagrangian_sub_zHat f c hα.ne' β x z lam mu
  rw [h, sub_self] at hsub
  have hnorm0 : ‖z - zHat α lam mu‖ ^ 2 = 0 := by
    have hmul := hsub.symm
    rw [mul_eq_zero] at hmul
    exact hmul.resolve_left (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Exact quadratic completion in `λ` around `λ̂(x, μ)`:
`reducedPLagrangian f c α β x (lambdaHat c α β x mu) mu - reducedPLagrangian f c α β x lam mu =
  (1 / (2 * ρ)) * ‖lam - lambdaHat c α β x mu‖ ^ 2`. -/
theorem reducedPLagrangian_sub_lambdaHat (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (lam mu : F) :
    reducedPLagrangian f c α β x (lambdaHat c α β x mu) mu -
        reducedPLagrangian f c α β x lam mu =
      (1 / (2 * rhoParam α β)) * ‖lam - lambdaHat c α β x mu‖ ^ 2 := by
  have hrho_pos := rhoParam_pos hα hβ
  have hnorm : ‖lam - lambdaHat c α β x mu‖ ^ 2 =
      ‖lam - mu‖ ^ 2 - 2 * rhoParam α β * ⟪lam - mu, c x⟫_ℝ +
        (rhoParam α β) ^ 2 * ‖c x‖ ^ 2 := by
    have hsplit : lam - lambdaHat c α β x mu = (lam - mu) - rhoParam α β • c x := by
      rw [lambdaHat_def]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hlamhat : ⟪lambdaHat c α β x mu, c x⟫_ℝ = ⟪mu, c x⟫_ℝ + rhoParam α β * ‖c x‖ ^ 2 := by
    rw [lambdaHat_def, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hlamhat_norm : ‖lambdaHat c α β x mu - mu‖ ^ 2 = (rhoParam α β) ^ 2 * ‖c x‖ ^ 2 := by
    rw [lambdaHat_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner_split : ⟪lam, c x⟫_ℝ = ⟪mu, c x⟫_ℝ + ⟪lam - mu, c x⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [reducedPLagrangian_def, reducedPLagrangian_def, hlamhat, hlamhat_norm, hinner_split, hnorm]
  field_simp [hrho_pos.ne']
  ring

/-- Global optimality of `λ̂(x, μ)` maximizing `λ ↦ L_β(x, ẑ(λ, μ), λ, μ)` when `0 < α` and
`0 ≤ β`. -/
theorem isMaxOn_reducedPLagrangian_lam (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (mu : F) :
    IsMaxOn (fun lam ↦ reducedPLagrangian f c α β x lam mu) Set.univ (lambdaHat c α β x mu) :=
  fun lam _ ↦
    sub_nonneg.mp <| (reducedPLagrangian_sub_lambdaHat f c hα hβ x lam mu).symm ▸
      mul_nonneg (one_div_nonneg.mpr (mul_pos two_pos (rhoParam_pos hα hβ)).le) (sq_nonneg _)

/-- Uniqueness of the `λ`-maximizer `λ̂(x, μ)` of `reducedPLagrangian`. -/
theorem reducedPLagrangian_eq_lambdaHat_iff (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (lam mu : F) :
    reducedPLagrangian f c α β x lam mu =
        reducedPLagrangian f c α β x (lambdaHat c α β x mu) mu ↔
      lam = lambdaHat c α β x mu := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hrho_pos := rhoParam_pos hα hβ
  have hsub := reducedPLagrangian_sub_lambdaHat f c hα hβ x lam mu
  rw [h, sub_self] at hsub
  have hnorm0 : ‖lam - lambdaHat c α β x mu‖ ^ 2 = 0 := by
    have hmul := hsub.symm
    rw [mul_eq_zero] at hmul
    exact hmul.resolve_left (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Value of `reducedPLagrangian` at its `λ`-maximizer `λ̂(x, μ) = μ + ρ • c(x)`:
`f(x) + ⟪μ, c(x)⟫ + (ρ / 2) * ‖c(x)‖ ^ 2`. -/
theorem reducedPLagrangian_lambdaHat_eq (f : E → ℝ) (c : E → F) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (mu : F) :
    reducedPLagrangian f c α β x (lambdaHat c α β x mu) mu =
      f x + ⟪mu, c x⟫_ℝ + (rhoParam α β / 2) * ‖c x‖ ^ 2 := by
  have hrho_pos := rhoParam_pos hα hβ
  rw [reducedPLagrangian_def, lambdaHat_def, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hrho_pos.ne']
  ring

end PLagrangianDefs

/-! ### 3. Partial Gradient Formulas for `pLagrangian` -/

section PLagrangianGradients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Fréchet derivative of `x ↦ ⟪lam, c x⟫` is `(innerSL ℝ lam).comp Jc` whenever
`HasFDerivAt c Jc x`. -/
private lemma hasFDerivAt_inner_const_comp (c : E → F) (lam : F) {x : E} {Jc : E →L[ℝ] F}
    (hc : HasFDerivAt c Jc x) :
    HasFDerivAt (fun y ↦ ⟪lam, c y⟫_ℝ) ((innerSL ℝ lam).comp Jc) x :=
  (ContinuousLinearMap.hasFDerivAt (innerSL ℝ lam)).comp x hc

/-- `HasGradientAt` formula for `x ↦ pLagrangian f c α β x z lam mu`. -/
theorem hasGradientAt_pLagrangian_x (f : E → ℝ) (c : E → F) (α β : ℝ) {x : E} (z lam mu : F)
    {gf : E} {Jc : E →L[ℝ] F} (hf : HasGradientAt f gf x) (hc : HasFDerivAt c Jc x) :
    HasGradientAt (fun y ↦ pLagrangian f c α β y z lam mu) (gf + Jc.adjoint lam) x := by
  have hinner_fderiv : HasFDerivAt (fun y ↦ ⟪lam, c y⟫_ℝ)
      (InnerProductSpace.toDual ℝ E (Jc.adjoint lam)) x := by
    refine (hasFDerivAt_inner_const_comp c lam hc).congr_fderiv ?_
    ext v
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  have hsum_fderiv : HasFDerivAt (fun y ↦ f y + ⟪lam, c y⟫_ℝ)
      (InnerProductSpace.toDual ℝ E (gf + Jc.adjoint lam)) x := by
    rw [map_add]
    exact hf.hasFDerivAt.add hinner_fderiv
  have heq : (fun y ↦ pLagrangian f c α β y z lam mu) =
      fun y ↦ (f y + ⟪lam, c y⟫_ℝ) +
        (-⟪lam, z⟫_ℝ + ⟪mu, z⟫_ℝ + (α / 2) * ‖z‖ ^ 2 - (β / 2) * ‖lam - mu‖ ^ 2) := by
    ext y
    rw [pLagrangian_def, inner_sub_right]
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact hsum_fderiv.add_const _

/-- Gradient formula for `x ↦ pLagrangian f c α β x z lam mu`:
`∇_x L_β(x, z, λ, μ) = ∇f(x) + (Dc(x))^* λ`. -/
theorem gradient_pLagrangian_x (f : E → ℝ) (c : E → F) (α β : ℝ) {x : E} (z lam mu : F)
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x) :
    gradient (fun y ↦ pLagrangian f c α β y z lam mu) x =
      gradient f x + (fderiv ℝ c x).adjoint lam :=
  (hasGradientAt_pLagrangian_x f c α β z lam mu hf.hasGradientAt hc.hasFDerivAt).gradient

/-- Equivalence between `IsKKTPoint` and projected gradient stationarity of `pLagrangian` at any
`(z, μ)` when `X` is closed and convex, `x⋆ ∈ X`, `η > 0`, and `f, c` are differentiable at
`x⋆`. -/
theorem isKKTPoint_iff_metricProj {X : Set E} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : E → ℝ} {c : E → F} {xStar : E} (hx : xStar ∈ X) (lamStar : F)
    {α β η : ℝ} (hη : 0 < η) (z mu : F)
    (hf : DifferentiableAt ℝ f xStar) (hc : DifferentiableAt ℝ c xStar) :
    IsKKTPoint X f c xStar lamStar ↔
      c xStar = 0 ∧
        Optimization.metricProj X
          (xStar - η⁻¹ • gradient (fun y ↦ pLagrangian f c α β y z lamStar mu) xStar) =
          xStar := by
  rw [isKKTPoint_iff, gradient_pLagrangian_x f c α β z lamStar mu hf hc]
  refine and_congr_right fun _ ↦ ?_
  set g : E := gradient f xStar + (fderiv ℝ c xStar).adjoint lamStar
  have htfae := Optimization.criticality_tfae hclosed hconv hx (η⁻¹ • g)
  have hproj_iff :
      Optimization.metricProj X (xStar - η⁻¹ • g) = xStar ↔
        -(η⁻¹ • g) ∈ Optimization.normalCone X xStar :=
    htfae.out 1 3
  rw [hproj_iff, ← smul_neg]
  refine ⟨fun h ↦ Optimization.smul_mem_normalCone (inv_pos.mpr hη).le h, fun h ↦ ?_⟩
  simpa [smul_smul, hη.ne'] using Optimization.smul_mem_normalCone hη.le h

end PLagrangianGradients

section PLagrangianGradientsMu

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `HasGradientAt` formula for `μ ↦ pLagrangian f c α β x z lam mu`:
`∇_μ L_β(x, z, λ, μ) = z + β • (λ - μ)`. -/
theorem hasGradientAt_pLagrangian_mu (f : E → ℝ) (c : E → F) (α β : ℝ) (x : E)
    (z lam mu : F) :
    HasGradientAt (fun nu ↦ pLagrangian f c α β x z lam nu) (z + β • (lam - mu)) mu := by
  have h1 : HasFDerivAt (fun nu : F ↦ ⟪nu, z⟫_ℝ)
      (InnerProductSpace.toDual ℝ F z) mu := by
    have heq1 : (fun nu : F ↦ ⟪nu, z⟫_ℝ) = (InnerProductSpace.toDual ℝ F z) := by
      ext nu; simp [real_inner_comm]
    rw [heq1]
    exact ContinuousLinearMap.hasFDerivAt (InnerProductSpace.toDual ℝ F z)
  have h2 : HasFDerivAt (fun nu : F ↦ (1 / 2 : ℝ) * ‖lam - nu‖ ^ 2)
      (InnerProductSpace.toDual ℝ F (-(lam - mu))) mu := by
    have hnorm : HasFDerivAt (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        (InnerProductSpace.toDual ℝ F (lam - mu)) (lam - mu) := by
      refine ((hasStrictFDerivAt_norm_sq (lam - mu)).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        ?_
      ext v
      simp
    have hsub : HasFDerivAt (fun nu : F ↦ lam - nu) (-ContinuousLinearMap.id ℝ F) mu :=
      (hasFDerivAt_id mu).const_sub lam
    refine (hnorm.comp mu hsub).congr_fderiv ?_
    ext v
    simp
  have h2s : HasFDerivAt (fun nu : F ↦ (β / 2) * ‖lam - nu‖ ^ 2)
      (InnerProductSpace.toDual ℝ F (-(β • (lam - mu)))) mu := by
    have hmul : HasFDerivAt (fun nu : F ↦ β * ((1 / 2 : ℝ) * ‖lam - nu‖ ^ 2))
        (β • InnerProductSpace.toDual ℝ F (-(lam - mu))) mu := h2.const_mul β
    have hfun : (fun nu : F ↦ (β / 2) * ‖lam - nu‖ ^ 2) =
        fun nu : F ↦ β * ((1 / 2 : ℝ) * ‖lam - nu‖ ^ 2) := by
      ext nu; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp
    ring
  have heq : (fun nu ↦ pLagrangian f c α β x z lam nu) =
      fun nu ↦ (f x + ⟪lam, c x - z⟫_ℝ + (α / 2) * ‖z‖ ^ 2) +
        (⟪nu, z⟫_ℝ - (β / 2) * ‖lam - nu‖ ^ 2) := by
    ext nu; rw [pLagrangian_def]; ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine ((h1.sub h2s).const_add _).congr_fderiv ?_
  ext v
  simp

/-- Gradient formula for `μ ↦ pLagrangian f c α β x z lam mu`. -/
theorem gradient_pLagrangian_mu (f : E → ℝ) (c : E → F) (α β : ℝ) (x : E) (z lam mu : F) :
    gradient (fun nu ↦ pLagrangian f c α β x z lam nu) mu = z + β • (lam - mu) :=
  (hasGradientAt_pLagrangian_mu f c α β x z lam mu).gradient

/-- At `z = ẑ(λ, μ)`, the `μ`-gradient of `pLagrangian` simplifies to `ρ⁻¹ • (λ - μ)`. -/
theorem gradient_pLagrangian_mu_at_zHat (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (x : E) (lam mu : F) :
    gradient (fun nu ↦ pLagrangian f c α β x (zHat α lam mu) lam nu) mu =
      (rhoParam α β)⁻¹ • (lam - mu) := by
  rw [gradient_pLagrangian_mu, zHat_def, ← add_smul, inv_rhoParam_eq hα hβ]

end PLagrangianGradientsMu

end Papers.arxiv_2305_05009
