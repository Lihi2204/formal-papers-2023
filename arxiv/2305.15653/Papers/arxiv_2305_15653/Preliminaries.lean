module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang,
"Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems",
arXiv:2305.15653 (v1), https://arxiv.org/abs/2305.15653.
Original paper copyright (c) 2023 Hui Ouyang, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SaddleSubdiff

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Preliminaries and Saddle-Point Examples for `arXiv:2305.15653v1`

Lean 4 formalization (under standard Lean axioms) of Section 1 (Introduction), Section 2
(Preliminaries), Fact 2.1, Example 2.1, and Examples 2.2(i)–(ii) of Hui Ouyang, *Alternating
Subgradient Methods for Convex-Concave Saddle-Point Problems*
(`ccspp_subgradient.tex`, `arXiv:2305.15653v1`).

## Main declarations

- **Hilbert direct sum, minimax value, and Fact 2.1**:
  `Papers.arxiv_2305_15653.hilbertProd_inner_eq`,
  `Papers.arxiv_2305_15653.hilbertProd_norm_sq_eq`,
  `Papers.arxiv_2305_15653.minimax_ereal_eq_of_isSaddlePointOn`,
  `Papers.arxiv_2305_15653.saddlePoint_characterization_tfae`.
- **Example 2.1 (separable differentiable saddle kernels)**:
  `Papers.arxiv_2305_15653.separableDiffSaddleFun`,
  `Papers.arxiv_2305_15653.separableDiffSaddleFun_def`,
  `Papers.arxiv_2305_15653.separableDiffSaddleFun_apply`,
  `Papers.arxiv_2305_15653.convexOn_separableDiffSaddleFun_left`,
  `Papers.arxiv_2305_15653.concaveOn_separableDiffSaddleFun_right`,
  `Papers.arxiv_2305_15653.isSaddlePointOn_separableDiffSaddleFun_iff`.
- **Example 2.2(i) (scalar quadratic Lagrangian)**:
  `Papers.arxiv_2305_15653.quadBoxConstraintSet`,
  `Papers.arxiv_2305_15653.quadToyPrimalObj`,
  `Papers.arxiv_2305_15653.quadToyLagrangian`,
  `Papers.arxiv_2305_15653.quadToyDualObj`,
  `Papers.arxiv_2305_15653.iInf_quadToyLagrangian_eq_dualObj`,
  `Papers.arxiv_2305_15653.isMinOn_quadToyPrimalObj_two`,
  `Papers.arxiv_2305_15653.isMaxOn_quadToyDualObj_two`,
  `Papers.arxiv_2305_15653.isSaddlePointOn_quadToyLagrangian_two_two`,
  `Papers.arxiv_2305_15653.minimax_quadToyLagrangian`.
- **Example 2.2(ii) (inequality-form LP Lagrangian)**:
  `Papers.arxiv_2305_15653.ineqLpLagrangian`,
  `Papers.arxiv_2305_15653.IsUpperIneqLpPrimalOptimal`,
  `Papers.arxiv_2305_15653.IsUpperIneqLpDualOptimal`,
  `Papers.arxiv_2305_15653.ineqLp_strong_duality`,
  `Papers.arxiv_2305_15653.isSaddlePointOn_ineqLpLagrangian`,
  `Papers.arxiv_2305_15653.minimax_ineqLpLagrangian`,
  `Papers.arxiv_2305_15653.exists_nontrivial_ineqLp_primal_dual_optimal`.

## Source correspondence

Anchored to `ccspp_subgradient.tex` (`arXiv:2305.15653v1`):
- Section 1: `hilbertProd_inner_eq`, `hilbertProd_norm_sq_eq`,
  `minimax_ereal_eq_of_isSaddlePointOn`.
- Section 2:
  `saddlePoint_characterization_tfae`.
- Example 2.1: `separableDiffSaddleFun`,
  `isSaddlePointOn_separableDiffSaddleFun_iff`.
- Example 2.2: `quadToyLagrangian`,
  `isSaddlePointOn_quadToyLagrangian_two_two`, `minimax_quadToyLagrangian`,
  `ineqLpLagrangian`, `ineqLp_strong_duality`, `isSaddlePointOn_ineqLpLagrangian`,
  `minimax_ineqLpLagrangian`.

## Formalization Notes

None in the sections covered by this module (see `README.md#formalization-notes`).
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_15653

private lemma biInf_univ_eq {α β : Type*} [CompleteLattice β] (g : α → β) :
    (⨅ x ∈ (Set.univ : Set α), g x) = ⨅ x, g x := by simp

/-! ### 1. Hilbert direct sum inner product, norm, minimax value, and saddle equivalences -/

section HilbertDirectSumAndSaddle
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Inner product on the `L²`-Hilbert direct sum `WithLp 2 (H₁ × H₂)`:
`⟪(x, y), (u, v)⟫_ℝ = ⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ`. -/
theorem hilbertProd_inner_eq (x u : H₁) (y v : H₂) :
    ⟪WithLp.toLp 2 (x, y), WithLp.toLp 2 (u, v)⟫_ℝ = ⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ := by
  rw [WithLp.prod_inner_apply]

/-- Squared norm on the `L²`-Hilbert direct sum `WithLp 2 (H₁ × H₂)`:
`‖(x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem hilbertProd_norm_sq_eq (x : H₁) (y : H₂) :
    ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hilbertProd_inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Extended-real minimax value equality at any feasible saddle point `(xStar, yStar) ∈ X × Y`. -/
theorem minimax_ereal_eq_of_isSaddlePointOn {α β : Type*} {X : Set α} {Y : Set β}
    {f : α → β → ℝ} {xStar : α} {yStar : β} (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hsp : IsSaddlePointOn X Y f xStar yStar) :
    (⨆ y ∈ Y, ⨅ x ∈ X, (f x y : EReal)) = (f xStar yStar : EReal) ∧
      (⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal)) = (f xStar yStar : EReal) :=
  (isSaddlePointOn_value hxStar hyStar
    (fun x hx y hy ↦ EReal.coe_le_coe_iff.mpr (hsp x hx y hy))).symm

/-- Three-way characterization of a feasible saddle point `(xBar, yBar) ∈ X × Y` of
`f : H₁ → H₂ → ℝ` via `IsSaddlePointOn`, nonpositivity of the saddle gap, and zero inclusion in the
constrained partial subdifferentials. -/
theorem saddlePoint_characterization_tfae {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {xBar : H₁} {yBar : H₂} (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y) :
    List.TFAE [
      IsSaddlePointOn X Y f xBar yBar,
      ∀ x ∈ X, ∀ y ∈ Y, f xBar y - f x yBar ≤ 0,
      (0 : H₁) ∈ subdiffOn X (fun x ↦ f x yBar) xBar ∧
        (0 : H₂) ∈ subdiffOn Y (fun y ↦ -f xBar y) yBar] := by
  tfae_have 1 ↔ 2 := isSaddlePointOn_iff_forall_sub_nonpos
  tfae_have 1 ↔ 3 := isSaddlePointOn_iff_zero_mem_subdiffOn hxBar hyBar
  tfae_finish

end HilbertDirectSumAndSaddle

/-! ### 2. Separable differentiable convex-concave saddle kernels -/

section SeparableDiffSaddle

/-- Separable saddle kernel `separableDiffSaddleFun f₁ f₂ x y = f₁ x - f₂ y`. -/
@[nolint defsWithUnderscore]
def separableDiffSaddleFun {H₁ H₂ : Type*} (f₁ : H₁ → ℝ) (f₂ : H₂ → ℝ) (x : H₁) (y : H₂) : ℝ :=
  f₁ x - f₂ y

/-- Definitional unfolding of `separableDiffSaddleFun`. -/
theorem separableDiffSaddleFun_def {H₁ H₂ : Type*} (f₁ : H₁ → ℝ) (f₂ : H₂ → ℝ) :
    separableDiffSaddleFun f₁ f₂ = fun x y ↦ f₁ x - f₂ y := by rfl

@[simp, grind =] theorem separableDiffSaddleFun_apply {H₁ H₂ : Type*} (f₁ : H₁ → ℝ) (f₂ : H₂ → ℝ)
    (x : H₁) (y : H₂) : separableDiffSaddleFun f₁ f₂ x y = f₁ x - f₂ y := by rfl

/-- When `f₁` is convex on `X`, `x ↦ separableDiffSaddleFun f₁ f₂ x y` is convex on `X`. -/
theorem convexOn_separableDiffSaddleFun_left {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    {X : Set H₁} {f₁ : H₁ → ℝ} (hf₁ : ConvexOn ℝ X f₁) (f₂ : H₂ → ℝ) (y : H₂) :
    ConvexOn ℝ X (fun x ↦ separableDiffSaddleFun f₁ f₂ x y) := by
  refine ⟨hf₁.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hc := hf₁.2 hx₁ hx₂ ha hb hab
  simp only [separableDiffSaddleFun_apply, smul_eq_mul] at hc ⊢
  have hb' : b = 1 - a := by linarith
  rw [hb'] at hc ⊢; linarith

/-- When `f₂` is convex on `Y`, `y ↦ separableDiffSaddleFun f₁ f₂ x y` is concave on `Y`. -/
theorem concaveOn_separableDiffSaddleFun_right {H₁ H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂]
    {Y : Set H₂} (f₁ : H₁ → ℝ) {f₂ : H₂ → ℝ} (hf₂ : ConvexOn ℝ Y f₂) (x : H₁) :
    ConcaveOn ℝ Y (fun y ↦ separableDiffSaddleFun f₁ f₂ x y) := by
  refine ⟨hf₂.1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hc := hf₂.2 hy₁ hy₂ ha hb hab
  simp only [separableDiffSaddleFun_apply, smul_eq_mul] at hc ⊢
  have hb' : b = 1 - a := by linarith
  rw [hb'] at hc ⊢; linarith

/-- On real Hilbert spaces `H₁` and `H₂`, for globally convex and Fréchet differentiable
`f₁ : H₁ → ℝ` and `f₂ : H₂ → ℝ`, `(xBar, yBar)` is a global saddle point of
`separableDiffSaddleFun f₁ f₂` iff `0 = gradient f₁ xBar` and `0 = gradient f₂ yBar`. -/
theorem isSaddlePointOn_separableDiffSaddleFun_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f₁ : H₁ → ℝ} {f₂ : H₂ → ℝ} {xBar : H₁} {yBar : H₂}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hd₁ : Differentiable ℝ f₁)
    (hf₂ : ConvexOn ℝ Set.univ f₂) (hd₂ : Differentiable ℝ f₂) :
    IsSaddlePointOn Set.univ Set.univ (separableDiffSaddleFun f₁ f₂) xBar yBar ↔
      (0 : H₁) = gradient f₁ xBar ∧ (0 : H₂) = gradient f₂ yBar := by
  rw [separableDiffSaddleFun_def, isSaddlePointOn_univ_sub_iff_gradient_eq_zero hf₁ hd₁ hf₂ hd₂,
    @eq_comm H₁, @eq_comm H₂]

end SeparableDiffSaddle

/-! ### 3. Scalar quadratic box-constrained Lagrangian duality -/

section QuadToyExample

/-- Feasible interval `{x : ℝ | (x - 2) * (x - 4) ≤ 0}` of the scalar quadratic primal problem. -/
@[nolint defsWithUnderscore]
def quadBoxConstraintSet : Set ℝ := {x : ℝ | (x - 2) * (x - 4) ≤ 0}

/-- Definitional unfolding of `quadBoxConstraintSet`. -/
theorem quadBoxConstraintSet_def : quadBoxConstraintSet = {x : ℝ | (x - 2) * (x - 4) ≤ 0} := by rfl

@[grind =] theorem mem_quadBoxConstraintSet_iff {x : ℝ} :
    x ∈ quadBoxConstraintSet ↔ 2 ≤ x ∧ x ≤ 4 := by
  rw [quadBoxConstraintSet_def, Set.mem_ofPred]
  exact ⟨fun h ↦ ⟨by by_contra hx; nlinarith, by by_contra hx; nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- Primal objective `quadToyPrimalObj x = x ^ 2 + 1` of the scalar quadratic toy problem. -/
@[nolint defsWithUnderscore]
def quadToyPrimalObj (x : ℝ) : ℝ := x ^ 2 + 1

/-- Definitional unfolding of `quadToyPrimalObj`. -/
theorem quadToyPrimalObj_def : quadToyPrimalObj = fun x : ℝ ↦ x ^ 2 + 1 := by rfl

@[simp, grind =] theorem quadToyPrimalObj_apply (x : ℝ) : quadToyPrimalObj x = x ^ 2 + 1 := by rfl

/-- Lagrangian `quadToyLagrangian x y = x ^ 2 + 1 + y * (x - 2) * (x - 4)`. -/
@[nolint defsWithUnderscore]
def quadToyLagrangian (x y : ℝ) : ℝ := x ^ 2 + 1 + y * (x - 2) * (x - 4)

/-- Definitional unfolding of `quadToyLagrangian`. -/
theorem quadToyLagrangian_def :
    quadToyLagrangian = fun x y : ℝ ↦ x ^ 2 + 1 + y * (x - 2) * (x - 4) := by rfl

@[simp, grind =] theorem quadToyLagrangian_apply (x y : ℝ) :
    quadToyLagrangian x y = x ^ 2 + 1 + y * (x - 2) * (x - 4) := by rfl

/-- Expanded polynomial form `quadToyLagrangian x y = x ^ 2 * (1 + y) - 6 * x * y + 8 * y + 1`. -/
theorem quadToyLagrangian_eq_expanded (x y : ℝ) :
    quadToyLagrangian x y = x ^ 2 * (1 + y) - 6 * x * y + 8 * y + 1 := by
  rw [quadToyLagrangian_apply]; ring

/-- For `0 ≤ y`, `x ↦ quadToyLagrangian x y` is globally convex on `ℝ`. -/
theorem convexOn_quadToyLagrangian_left {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun x ↦ quadToyLagrangian x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadToyLagrangian_eq_expanded]
  have h1y : 0 ≤ 1 + y := add_nonneg zero_le_one hy
  have hb' : b = 1 - a := by linarith
  have hdiff : a * (x₁ ^ 2 * (1 + y) - 6 * x₁ * y + 8 * y + 1) +
        b * (x₂ ^ 2 * (1 + y) - 6 * x₂ * y + 8 * y + 1) -
        ((a * x₁ + b * x₂) ^ 2 * (1 + y) - 6 * (a * x₁ + b * x₂) * y + 8 * y + 1) =
      (1 + y) * (a * b * (x₁ - x₂) ^ 2) := by rw [hb']; ring
  linarith [show 0 ≤ (1 + y) * (a * b * (x₁ - x₂) ^ 2) by positivity]

/-- For every `x : ℝ`, `y ↦ quadToyLagrangian x y` is concave on `Set.Ici 0`. -/
theorem concaveOn_quadToyLagrangian_right (x : ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun y ↦ quadToyLagrangian x y) := by
  refine ⟨convex_Ici 0, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, quadToyLagrangian_apply]
  have hb' : b = 1 - a := by linarith
  rw [hb']; linarith

/-- Dual objective `quadToyDualObj y = 10 - y - 9 / (y + 1)` of the scalar quadratic toy problem. -/
@[nolint defsWithUnderscore]
noncomputable def quadToyDualObj (y : ℝ) : ℝ := 10 - y - 9 / (y + 1)

/-- Definitional unfolding of `quadToyDualObj`. -/
theorem quadToyDualObj_def : quadToyDualObj = fun y : ℝ ↦ 10 - y - 9 / (y + 1) := by rfl

@[simp, grind =] theorem quadToyDualObj_apply (y : ℝ) :
    quadToyDualObj y = 10 - y - 9 / (y + 1) := by rfl

/-- Partial infimum formula for `quadToyLagrangian`: for `0 ≤ y`,
`(⨅ x : ℝ, (quadToyLagrangian x y : EReal)) = (quadToyDualObj y : EReal)`. -/
theorem iInf_quadToyLagrangian_eq_dualObj {y : ℝ} (hy : 0 ≤ y) :
    (⨅ x : ℝ, (quadToyLagrangian x y : EReal)) = (quadToyDualObj y : EReal) := by
  have hy1 : 0 < y + 1 := by linarith
  have hsq (x : ℝ) :
      quadToyLagrangian x y = quadToyDualObj y + (y + 1) * (x - 3 * y / (y + 1)) ^ 2 := by
    rw [quadToyLagrangian_eq_expanded, quadToyDualObj_apply]; field_simp [hy1.ne']; ring
  refine le_antisymm ?_ (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr ?_)
  · refine iInf_le_of_le (3 * y / (y + 1)) (EReal.coe_le_coe_iff.mpr ?_)
    rw [hsq, sub_self]; norm_num
  · rw [hsq]; linarith [show 0 ≤ (y + 1) * (x - 3 * y / (y + 1)) ^ 2 by positivity]

/-- Primal optimality of `x* = 2` for `quadToyPrimalObj` on `quadBoxConstraintSet` (value `5`). -/
theorem isMinOn_quadToyPrimalObj_two :
    (2 : ℝ) ∈ quadBoxConstraintSet ∧
      IsMinOn quadToyPrimalObj quadBoxConstraintSet 2 ∧ quadToyPrimalObj 2 = 5 := by
  refine ⟨by rw [mem_quadBoxConstraintSet_iff]; norm_num, fun x hx ↦ ?_,
    by norm_num [quadToyPrimalObj_apply]⟩
  rw [mem_quadBoxConstraintSet_iff] at hx
  change quadToyPrimalObj 2 ≤ quadToyPrimalObj x
  simp only [quadToyPrimalObj_apply]; nlinarith [hx.1]

/-- Dual optimality of `y* = 2` for `quadToyDualObj` on `Set.Ici 0` with optimal value `5`. -/
theorem isMaxOn_quadToyDualObj_two :
    (2 : ℝ) ∈ Set.Ici 0 ∧ IsMaxOn quadToyDualObj (Set.Ici 0) 2 ∧ quadToyDualObj 2 = 5 := by
  refine ⟨by norm_num, fun y hy ↦ ?_, by norm_num [quadToyDualObj_apply]⟩
  have hy1 : 0 < y + 1 := by linarith [show 0 ≤ y from hy]
  change quadToyDualObj y ≤ quadToyDualObj 2
  have hdiff : quadToyDualObj 2 - quadToyDualObj y = (y - 2) ^ 2 / (y + 1) := by
    rw [quadToyDualObj_apply, quadToyDualObj_apply]; field_simp [hy1.ne']; ring
  linarith [show 0 ≤ (y - 2) ^ 2 / (y + 1) by positivity]

/-- `(2, 2)` is a saddle point of `quadToyLagrangian` on `Set.univ × Set.Ici 0` with value `5`. -/
theorem isSaddlePointOn_quadToyLagrangian_two_two :
    IsSaddlePointOn Set.univ (Set.Ici (0 : ℝ)) quadToyLagrangian 2 2 ∧
      quadToyLagrangian 2 2 = 5 := by
  refine ⟨fun x _ y _ ↦ ?_, by norm_num [quadToyLagrangian_apply]⟩
  rw [quadToyLagrangian_apply, quadToyLagrangian_apply]
  have hleft : (2 : ℝ) ^ 2 + 1 + y * (2 - 2) * (2 - 4) = 5 := by ring
  have hright : x ^ 2 + 1 + 2 * (x - 2) * (x - 4) = 5 + 3 * (x - 2) ^ 2 := by ring
  rw [hleft, hright]; linarith [sq_nonneg (x - 2)]

/-- Minimax and maximin equality for `quadToyLagrangian` on `ℝ × ℝ_+`: both equal `5` in `EReal`. -/
theorem minimax_quadToyLagrangian :
    (⨆ y ∈ Set.Ici (0 : ℝ), ⨅ x : ℝ, (quadToyLagrangian x y : EReal)) = 5 ∧
      (⨅ x : ℝ, ⨆ y ∈ Set.Ici (0 : ℝ), (quadToyLagrangian x y : EReal)) = 5 := by
  obtain ⟨hsp, hval⟩ := isSaddlePointOn_quadToyLagrangian_two_two
  obtain ⟨hmaximin, hminimax⟩ :=
    minimax_ereal_eq_of_isSaddlePointOn (Set.mem_univ (2 : ℝ)) (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
      hsp
  simp only [biInf_univ_eq, hval] at hmaximin hminimax
  exact ⟨hmaximin, hminimax⟩

end QuadToyExample

/-! ### 4. Inequality-form linear programming Lagrangian duality -/

section IneqLpExample

/-- Lagrangian `ineqLpLagrangian A b c x y = c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b)` of
`min {c ⬝ᵥ x : A *ᵥ x ≤ b}`. -/
@[nolint defsWithUnderscore]
def ineqLpLagrangian {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (x : n → ℝ) (y : m → ℝ) : ℝ := c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b)

/-- Definitional unfolding of `ineqLpLagrangian`. -/
theorem ineqLpLagrangian_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) : ineqLpLagrangian A b c = fun x y ↦ c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) := by rfl

@[simp, grind =] theorem ineqLpLagrangian_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) (y : m → ℝ) :
    ineqLpLagrangian A b c x y = c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) := by rfl

/-- Dual-grouped algebraic form `ineqLpLagrangian A b c x y = -b ⬝ᵥ y + (Aᵀ *ᵥ y + c) ⬝ᵥ x`. -/
theorem ineqLpLagrangian_eq_dualForm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) (y : m → ℝ) :
    ineqLpLagrangian A b c x y = -b ⬝ᵥ y + (Aᵀ *ᵥ y + c) ⬝ᵥ x := by
  have hmul : y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [ineqLpLagrangian_apply, dotProduct_sub, hmul, dotProduct_comm y b, add_dotProduct,
    neg_dotProduct]
  ring

/-- Bilinear expanded form `ineqLpLagrangian A b c x y = y ⬝ᵥ (A *ᵥ x) + c ⬝ᵥ x - b ⬝ᵥ y`. -/
theorem ineqLpLagrangian_eq_bilinearForm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) (y : m → ℝ) :
    ineqLpLagrangian A b c x y = y ⬝ᵥ (A *ᵥ x) + c ⬝ᵥ x - b ⬝ᵥ y := by
  rw [ineqLpLagrangian_apply, dotProduct_sub, dotProduct_comm y b]; ring

/-- For every `y : m → ℝ`, `x ↦ ineqLpLagrangian A b c x y` is convex on `Set.univ`. -/
theorem convexOn_ineqLpLagrangian_left {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (y : m → ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ ineqLpLagrangian A b c x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ u v _ _ huv ↦ ?_⟩
  simp only [ineqLpLagrangian_eq_dualForm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hv' : v = 1 - u := by linarith
  rw [hv']; linarith

/-- For every `x : n → ℝ`, `y ↦ ineqLpLagrangian A b c x y` is concave on `{y | ∀ i, 0 ≤ y i}`. -/
theorem concaveOn_ineqLpLagrangian_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) :
    ConcaveOn ℝ {y : m → ℝ | ∀ i, 0 ≤ y i} (fun y ↦ ineqLpLagrangian A b c x y) := by
  refine ⟨fun y₁ hy₁ y₂ hy₂ u v hu hv _ i ↦
    add_nonneg (mul_nonneg hu (hy₁ i)) (mul_nonneg hv (hy₂ i)),
    fun y₁ _ y₂ _ u v _ _ huv ↦ ?_⟩
  simp only [ineqLpLagrangian_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hv' : v = 1 - u := by linarith
  rw [hv']; linarith

/-- Primal optimality for `min {c ⬝ᵥ x : A *ᵥ x ≤ b}` with sign-unrestricted `x : n → ℝ`. -/
@[nolint defsWithUnderscore]
def IsUpperIneqLpPrimalOptimal {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (xStar : n → ℝ) : Prop :=
  A *ᵥ xStar ≤ b ∧ ∀ x, A *ᵥ x ≤ b → c ⬝ᵥ xStar ≤ c ⬝ᵥ x

/-- Definitional unfolding of `IsUpperIneqLpPrimalOptimal`. -/
theorem isUpperIneqLpPrimalOptimal_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (xStar : n → ℝ) :
    IsUpperIneqLpPrimalOptimal A b c xStar =
      (A *ᵥ xStar ≤ b ∧ ∀ x, A *ᵥ x ≤ b → c ⬝ᵥ xStar ≤ c ⬝ᵥ x) := by rfl

@[grind =] theorem isUpperIneqLpPrimalOptimal_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {xStar : n → ℝ} :
    IsUpperIneqLpPrimalOptimal A b c xStar ↔
      A *ᵥ xStar ≤ b ∧ ∀ x, A *ᵥ x ≤ b → c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by exact Iff.rfl

/-- Dual optimality for `max {-b ⬝ᵥ y : y ≥ 0, Aᵀ *ᵥ y + c = 0}`. -/
@[nolint defsWithUnderscore]
def IsUpperIneqLpDualOptimal {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (yStar : m → ℝ) : Prop :=
  (∀ i, 0 ≤ yStar i) ∧ Aᵀ *ᵥ yStar + c = 0 ∧
    ∀ y, (∀ i, 0 ≤ y i) → Aᵀ *ᵥ y + c = 0 → -b ⬝ᵥ y ≤ -b ⬝ᵥ yStar

/-- Definitional unfolding of `IsUpperIneqLpDualOptimal`. -/
theorem isUpperIneqLpDualOptimal_def {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (yStar : m → ℝ) :
    IsUpperIneqLpDualOptimal A b c yStar =
      ((∀ i, 0 ≤ yStar i) ∧ Aᵀ *ᵥ yStar + c = 0 ∧
        ∀ y, (∀ i, 0 ≤ y i) → Aᵀ *ᵥ y + c = 0 → -b ⬝ᵥ y ≤ -b ⬝ᵥ yStar) := by rfl

@[grind =] theorem isUpperIneqLpDualOptimal_iff {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {yStar : m → ℝ} :
    IsUpperIneqLpDualOptimal A b c yStar ↔
      (∀ i, 0 ≤ yStar i) ∧ Aᵀ *ᵥ yStar + c = 0 ∧
        ∀ y, (∀ i, 0 ≤ y i) → Aᵀ *ᵥ y + c = 0 → -b ⬝ᵥ y ≤ -b ⬝ᵥ yStar := by exact Iff.rfl

private lemma upperIneq_primalFeasible_iff_unrestricted {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    A *ᵥ x ≤ b ↔ LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-b) x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  exact ⟨fun h i ↦ by simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using h i,
    fun h i ↦ by simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using h i⟩

private lemma upperIneq_dualFeasible_iff_unrestricted {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} :
    ((∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y + c = 0) ↔
      LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, Matrix.transpose_neg,
    Matrix.neg_mulVec]
  refine ⟨fun ⟨hy, heq⟩ ↦ ⟨funext fun j ↦ ?_, hy⟩, fun ⟨heq, hy⟩ ↦ ⟨hy, funext fun j ↦ ?_⟩⟩
  · have hj := congrFun heq j; simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hj ⊢
    linarith
  · have hj := congrFun heq j; simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hj ⊢
    linarith

/-- **Unconditional strong duality for upper-bound inequality linear programs**: if `xStar` is
primal optimal and `yStar` is dual optimal, then `c ⬝ᵥ xStar = -b ⬝ᵥ yStar`. -/
theorem ineqLp_strong_duality {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {xStar : n → ℝ} {yStar : m → ℝ}
    (hx : IsUpperIneqLpPrimalOptimal A b c xStar)
    (hy : IsUpperIneqLpDualOptimal A b c yStar) :
    c ⬝ᵥ xStar = -b ⬝ᵥ yStar := by
  have hx' : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-b) c xStar := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff]
    exact ⟨upperIneq_primalFeasible_iff_unrestricted.mp hx.1,
      fun x hxf ↦ hx.2 x (upperIneq_primalFeasible_iff_unrestricted.mpr hxf)⟩
  have hyFeas : LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c yStar :=
    upperIneq_dualFeasible_iff_unrestricted.mp ⟨hy.1, hy.2.1⟩
  obtain ⟨y₀, hy₀, hEq₀⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hx'
  obtain ⟨hy₀_nn, hy₀_eq⟩ := upperIneq_dualFeasible_iff_unrestricted.mpr hy₀
  refine le_antisymm (by rw [← hEq₀]; exact hy.2.2 y₀ hy₀_nn hy₀_eq) ?_
  exact LinearProgramming.unrestrictedIneq_weak_duality hx'.isUnrestrictedIneqPrimalFeasible hyFeas

/-- Any primal-dual optimal pair `(xStar, yStar)` of the upper-bound inequality linear program is a
saddle point of `ineqLpLagrangian A b c` on `Set.univ × {y | ∀ i, 0 ≤ y i}` with saddle value
`c ⬝ᵥ xStar`. -/
theorem isSaddlePointOn_ineqLpLagrangian {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {xStar : n → ℝ} {yStar : m → ℝ}
    (hx : IsUpperIneqLpPrimalOptimal A b c xStar)
    (hy : IsUpperIneqLpDualOptimal A b c yStar) :
    IsSaddlePointOn Set.univ {y : m → ℝ | ∀ i, 0 ≤ y i} (ineqLpLagrangian A b c) xStar yStar ∧
      ineqLpLagrangian A b c xStar yStar = c ⬝ᵥ xStar := by
  have hsd := ineqLp_strong_duality hx hy
  have hval_right (x : n → ℝ) : ineqLpLagrangian A b c x yStar = c ⬝ᵥ xStar := by
    rw [ineqLpLagrangian_eq_dualForm, hy.2.1, zero_dotProduct, add_zero, hsd]
  refine ⟨fun x _ y hy_nn ↦ ?_, hval_right xStar⟩
  rw [hval_right x, ineqLpLagrangian_apply]
  linarith [show y ⬝ᵥ (A *ᵥ xStar - b) ≤ 0 from
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hy_nn i) (sub_nonpos.mpr (hx.1 i))]

/-- Minimax and maximin equality for `ineqLpLagrangian A b c` at any primal-dual optimal pair
`(xStar, yStar)`. -/
theorem minimax_ineqLpLagrangian {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {xStar : n → ℝ} {yStar : m → ℝ}
    (hx : IsUpperIneqLpPrimalOptimal A b c xStar)
    (hy : IsUpperIneqLpDualOptimal A b c yStar) :
    (⨆ y ∈ {y : m → ℝ | ∀ i, 0 ≤ y i}, ⨅ x : n → ℝ, (ineqLpLagrangian A b c x y : EReal)) =
        (ineqLpLagrangian A b c xStar yStar : EReal) ∧
      (⨅ x : n → ℝ, ⨆ y ∈ {y : m → ℝ | ∀ i, 0 ≤ y i}, (ineqLpLagrangian A b c x y : EReal)) =
        (ineqLpLagrangian A b c xStar yStar : EReal) := by
  obtain ⟨hmaximin, hminimax⟩ :=
    minimax_ereal_eq_of_isSaddlePointOn (Set.mem_univ xStar) hy.1
      (isSaddlePointOn_ineqLpLagrangian hx hy).1
  simp only [biInf_univ_eq] at hmaximin hminimax
  exact ⟨hmaximin, hminimax⟩

/-- **Non-vacuity witness for Example 2.2(ii)**: on `m = 2, n = 2` with `A = 1`, `b = ![2, 3]`,
`c = ![-1, -2]`, `xStar = ![2, 3]`, and `yStar = ![1, 2]`, `IsUpperIneqLpPrimalOptimal` and
`IsUpperIneqLpDualOptimal` hold jointly on nonzero vectors with `c ⬝ᵥ xStar = -8 = -b ⬝ᵥ yStar`. -/
theorem exists_nontrivial_ineqLp_primal_dual_optimal :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c xStar yStar : Fin 2 → ℝ),
      A ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ xStar ≠ 0 ∧ yStar ≠ 0 ∧
      IsUpperIneqLpPrimalOptimal A b c xStar ∧
      IsUpperIneqLpDualOptimal A b c yStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![2, 3]
  let c : Fin 2 → ℝ := ![-1, -2]
  let xStar : Fin 2 → ℝ := ![2, 3]
  let yStar : Fin 2 → ℝ := ![1, 2]
  refine ⟨A, b, c, xStar, yStar, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; norm_num [b] at h0
  · intro h; have h0 := congrFun h 0; norm_num [c] at h0
  · intro h; have h0 := congrFun h 0; norm_num [xStar] at h0
  · intro h; have h0 := congrFun h 0; norm_num [yStar] at h0
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num [A, b, xStar], fun x hx ↦ ?_⟩
    have hx0 : x 0 ≤ 2 := by simpa [A, b] using hx 0
    have hx1 : x 1 ≤ 3 := by simpa [A, b] using hx 1
    simp only [dotProduct, Fin.sum_univ_two, c, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num [yStar], ?_, fun y _ hy ↦ ?_⟩
    · ext i; fin_cases i <;> simp [A, c, yStar]
    · have hy0 := congrFun hy 0
      have hy1 := congrFun hy 1
      simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, A, c,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 hy1
      have hy0_eq : y 0 = 1 := by linarith
      have hy1_eq : y 1 = 2 := by linarith
      simp only [dotProduct, Fin.sum_univ_two, b, yStar, hy0_eq, hy1_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

end IneqLpExample

end Papers.arxiv_2305_15653
