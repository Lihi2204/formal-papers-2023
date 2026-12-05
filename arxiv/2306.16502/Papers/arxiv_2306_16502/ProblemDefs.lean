module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variational Inequality Problem Setup and Operator Assumptions

Unconstrained variational inequalities on `EuclideanSpace ℝ (Fin d)`, canonical application
examples (nonlinear systems, loss minimization, convex-concave saddle-point games), and
operator regularity assumptions (`HasBoundedSolution`, `IsWQSM`, `HasLinearGrowth`,
`IsLipschitzOp`, `IsMonotoneOp`), formalized under standard Lean axioms.

## Main declarations

- **Unconstrained variational inequalities and examples**: `viSolutions`,
  `mem_viSolutions_iff_isVariationalInequalitySol`, `nonlinearSystemRoots`, `lossMinOperator`,
  `mem_viSolutions_lossMinOperator_iff`, `prodEuclidEquiv`, `saddleOperator`,
  `mem_viSolutions_saddleOperator_iff`, `mem_viSolutions_saddleOperator_iff_isSaddlePointOn`,
  `isMonotoneOperatorOn_saddleOperator`.
- **Operator assumptions**: `HasBoundedSolution`, `IsWQSM`,
  `IsWQSM.norm_sub_sq_le_of_mem_viSolutions`, `IsWQSM.viSolutions_subset_closedBall`,
  `IsWQSM.norm_sub_sq_le_four_mul`, `IsWQSM.viSolutions_eq_singleton_of_lam_zero`,
  `exists_isWQSM_norm_sub_sq_gt_div`, `HasLinearGrowth`, `IsLipschitzOp`, `IsMonotoneOp`.

## Source correspondence

Anchored to `arXiv:2306.16502v1`:
- `Body/Prelims.tex`: `\label{eq:vi}`,
  `\label{asm:lipschitz-lineargrowth}`.
- `Body/Games.tex`: `\label{asm:monotone}`, `\label{eq:mere_monotone}`.

## Formalization Notes

1. In the remark following `\label{asm:wqsm}` (`Body/Prelims.tex:58`), evaluating `\label{eq:wqsm}`
   at another solution `x₁ ∈ viSolutions V` yields `‖x₁ - xStar‖ ^ 2 ≤ lam / mu` around the anchor
   `xStar` (`IsWQSM.norm_sub_sq_le_of_mem_viSolutions`), so the solution set lies in the closed ball
   of radius `Real.sqrt (lam / mu)` around `xStar` (`IsWQSM.viSolutions_subset_closedBall`), while
   for two arbitrary solutions `x₁, x₂ ∈ viSolutions V` the sharp pairwise bound is
   `‖x₁ - x₂‖ ^ 2 ≤ 4 * (lam / mu)` (`IsWQSM.norm_sub_sq_le_four_mul`), witnessed to exceed
   `lam / mu` by `exists_isWQSM_norm_sub_sq_gt_div`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open Filter Set
open scoped BigOperators Topology

/-! ### 1. Variational Inequality Problem and Canonical Examples -/

section VariationalInequalityExamples

variable {d d₁ d₂ : ℕ}

/-- Unconstrained variational inequality solution set `{x | V x = 0}` of a single-valued operator
`V` on `EuclideanSpace ℝ (Fin d)`. -/
def viSolutions (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | V x = 0}

/-- Definitional unfolding of `viSolutions`. -/
theorem viSolutions_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    viSolutions V = {x | V x = 0} := by
  rfl

@[simp, grind =]
theorem mem_viSolutions_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ viSolutions V ↔ V x = 0 := by
  rfl

/-- Unconstrained root-finding `x ∈ viSolutions V` coincides with solving the Stampacchia
variational inequality `GameTheory.IsVariationalInequalitySol Set.univ V x` on the whole space. -/
theorem mem_viSolutions_iff_isVariationalInequalitySol
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ viSolutions V ↔ GameTheory.IsVariationalInequalitySol Set.univ V x := by
  rw [mem_viSolutions_iff, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun hx ↦ ⟨mem_univ x, fun y _ ↦ by simp [hx]⟩, fun ⟨_, hvi⟩ ↦ ?_⟩
  have h := hvi (x - V x) (mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (V x)])

/-- Root set `{x | F x = 0}` of a nonlinear system of equations `F` on `EuclideanSpace ℝ (Fin d)`.
-/
def nonlinearSystemRoots (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | F x = 0}

/-- Definitional unfolding of `nonlinearSystemRoots`. -/
theorem nonlinearSystemRoots_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlinearSystemRoots F = {x | F x = 0} := by
  rfl

@[simp, grind =]
theorem mem_nonlinearSystemRoots_iff {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonlinearSystemRoots F ↔ F x = 0 := by
  rfl

/-- For a nonlinear system `F`, unconstrained variational inequality solutions coincide with
`nonlinearSystemRoots F`. -/
theorem viSolutions_eq_nonlinearSystemRoots
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    viSolutions F = nonlinearSystemRoots F := by
  rfl

/-- Gradient operator `x ↦ gradient f x` associated with unconstrained loss minimization of
`f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def lossMinOperator (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient f x

/-- Definitional unfolding of `lossMinOperator`. -/
theorem lossMinOperator_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    lossMinOperator f = fun x ↦ gradient f x := by
  rfl

@[simp, grind =]
theorem lossMinOperator_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lossMinOperator f x = gradient f x := by
  rfl

/-- At a differentiable point `x` of `f`, `x` belongs to `viSolutions (lossMinOperator f)` if and
only if `x` is a critical point of `f` (`fderiv ℝ f x = 0`). -/
theorem mem_viSolutions_lossMinOperator_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    x ∈ viSolutions (lossMinOperator f) ↔ fderiv ℝ f x = 0 := by
  rw [mem_viSolutions_iff, lossMinOperator_apply]
  refine ⟨fun hg ↦ ?_, fun hd ↦ ?_⟩
  · have hgrad : HasGradientAt f 0 x := hg ▸ hf.hasGradientAt
    simpa using hgrad.hasFDerivAt.fderiv
  · have hfderiv : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := hd ▸ hf.hasFDerivAt
    simpa using hfderiv.hasGradientAt.gradient

/-- At a differentiable point `x` of `f`, `x ∈ viSolutions (lossMinOperator f)` is equivalent to
`HasFDerivAt f 0 x`. -/
theorem mem_viSolutions_lossMinOperator_iff_hasFDerivAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    x ∈ viSolutions (lossMinOperator f) ↔
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
  rw [mem_viSolutions_lossMinOperator_iff hf]
  exact ⟨fun h ↦ h ▸ hf.hasFDerivAt, fun h ↦ h.fderiv⟩

/-- Canonical linear isometry equivalence identifying the `L²` product
`WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))` with
`EuclideanSpace ℝ (Fin (d₁ + d₂))` via `Fin.addCases`. -/
def prodEuclidEquiv (d₁ d₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) where
  toFun p := WithLp.toLp 2 (Fin.addCases p.ofLp.1.ofLp p.ofLp.2.ofLp)
  invFun z := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd d₂ i)),
      WithLp.toLp 2 (fun j ↦ z.ofLp (Fin.natAdd d₁ j)))
  map_add' p q := by
    ext k
    exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  map_smul' c p := by
    ext k
    exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  left_inv p := by
    rcases p with ⟨⟨p₁, p₂⟩⟩
    apply WithLp.ofLp_injective
    dsimp only
    congr 1 <;> ext i <;> simp
  right_inv z := by
    ext k
    exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp

@[simp, grind =]
theorem prodEuclidEquiv_symm_fst (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ((prodEuclidEquiv d₁ d₂).symm z).fst =
      WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd d₂ i)) := by
  rfl

@[simp, grind =]
theorem prodEuclidEquiv_symm_snd (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ((prodEuclidEquiv d₁ d₂).symm z).snd =
      WithLp.toLp 2 (fun j ↦ z.ofLp (Fin.natAdd d₁ j)) := by
  rfl

/-- Inner-product preservation under `prodEuclidEquiv`. -/
theorem inner_prodEuclidEquiv (x₁ x₂ : EuclideanSpace ℝ (Fin d₁))
    (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    inner ℝ (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (x₁, y₁)))
        (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (x₂, y₂))) =
      inner ℝ x₁ x₂ + inner ℝ y₁ y₂ := by
  rw [(prodEuclidEquiv d₁ d₂).inner_map_map]
  rfl

/-- Squared-norm additivity under `prodEuclidEquiv`. -/
theorem norm_sq_prodEuclidEquiv (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    ‖prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (x₁, x₂))‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [(prodEuclidEquiv d₁ d₂).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Saddle-point gradient-descent-ascent operator `(∇_{x₁} L(x₁, x₂), -∇_{x₂} L(x₁, x₂))` on
`EuclideanSpace ℝ (Fin (d₁ + d₂))` associated with a payoff `L`. -/
def saddleOperator (L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  let p := ((prodEuclidEquiv d₁ d₂).symm z).ofLp
  prodEuclidEquiv d₁ d₂
    (WithLp.toLp 2 (gradient (fun u ↦ L u p.2) p.1, -gradient (fun v ↦ L p.1 v) p.2))

/-- Definitional unfolding of `saddleOperator`. -/
theorem saddleOperator_def (L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    saddleOperator L z =
      let p := ((prodEuclidEquiv d₁ d₂).symm z).ofLp
      prodEuclidEquiv d₁ d₂
        (WithLp.toLp 2 (gradient (fun u ↦ L u p.2) p.1, -gradient (fun v ↦ L p.1 v) p.2)) := by
  rfl

@[simp, grind =]
theorem saddleOperator_prodEuclidEquiv
    (L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    saddleOperator L (prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (x₁, x₂))) =
      prodEuclidEquiv d₁ d₂
        (WithLp.toLp 2 (gradient (fun u ↦ L u x₂) x₁, -gradient (fun v ↦ L x₁ v) x₂)) := by
  simp [saddleOperator]

/-- Variational inequality solutions of `saddleOperator L` correspond to partial-gradient critical
points of `L`. -/
theorem mem_viSolutions_saddleOperator_iff
    {L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d₁)} {x₂ : EuclideanSpace ℝ (Fin d₂)}
    (h₁ : DifferentiableAt ℝ (fun u ↦ L u x₂) x₁)
    (h₂ : DifferentiableAt ℝ (fun v ↦ L x₁ v) x₂) :
    prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (x₁, x₂)) ∈ viSolutions (saddleOperator L) ↔
      fderiv ℝ (fun u ↦ L u x₂) x₁ = 0 ∧ fderiv ℝ (fun v ↦ L x₁ v) x₂ = 0 := by
  rw [mem_viSolutions_iff, saddleOperator_prodEuclidEquiv, map_eq_zero_iff _
    (prodEuclidEquiv d₁ d₂).injective, ← WithLp.ofLp_eq_zero, Prod.mk_eq_zero, neg_eq_zero]
  exact and_congr (mem_viSolutions_lossMinOperator_iff h₁)
    (mem_viSolutions_lossMinOperator_iff h₂)

/-- First-order convexity inequality on `EuclideanSpace ℝ (Fin d)`: if `g` is convex on `Set.univ`
and differentiable at `x`, then `inner ℝ (gradient g x) (y - x) ≤ g y - g x` for all `y`. -/
theorem convexOn_univ_inner_gradient_le {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x)
    (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient g x) (y - x) ≤ g y - g x := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : x + (a * t₁ + b * t₂) • (y - x) =
        a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
      calc x + (a * t₁ + b * t₂) • (y - x)
          = (a + b) • x + (a * t₁ + b * t₂) • (y - x) := by rw [hab, one_smul]
        _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
            rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul]
            abel
    simpa only [φ, smul_eq_mul, hlin] using hconv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
  have hφ_deriv : HasDerivAt φ (inner ℝ (gradient g x) (y - x)) 0 := by
    have hcomp := hg.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    convert hcomp <;> rfl
  have hslope := hφ_conv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hφ_deriv
  simpa [φ, slope_def_field] using hslope

/-- First-order concavity inequality on `EuclideanSpace ℝ (Fin d)`: if `g` is concave on `Set.univ`
and differentiable at `x`, then `g y - g x ≤ inner ℝ (gradient g x) (y - x)` for all `y`. -/
theorem concaveOn_univ_sub_le_inner_gradient {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconc : ConcaveOn ℝ Set.univ g) {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x)
    (y : EuclideanSpace ℝ (Fin d)) :
    g y - g x ≤ inner ℝ (gradient g x) (y - x) := by
  have h := convexOn_univ_inner_gradient_le hconc.neg hg.neg y
  have hgrad : gradient (-g) x = -gradient g x := by
    have hneg : HasGradientAt (-g) (-gradient g x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hg.hasGradientAt.hasFDerivAt.neg
    exact hneg.gradient
  rw [Pi.neg_apply, Pi.neg_apply, hgrad, inner_neg_left] at h
  linarith

/-- For a payoff `L` that is convex in its first variable, concave in its second variable, and
partially differentiable at `(x₁, x₂)`, `(x₁, x₂)` solves `VI(saddleOperator L)` if and only if
`(x₁, x₂)` is a global saddle point `IsSaddlePointOn Set.univ Set.univ L x₁ x₂`. -/
theorem mem_viSolutions_saddleOperator_iff_isSaddlePointOn
    {L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d₁)} {x₂ : EuclideanSpace ℝ (Fin d₂)}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun u ↦ L u y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun v ↦ L x v))
    (h₁ : DifferentiableAt ℝ (fun u ↦ L u x₂) x₁)
    (h₂ : DifferentiableAt ℝ (fun v ↦ L x₁ v) x₂) :
    prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 (x₁, x₂)) ∈ viSolutions (saddleOperator L) ↔
      IsSaddlePointOn Set.univ Set.univ L x₁ x₂ := by
  rw [mem_viSolutions_saddleOperator_iff h₁ h₂]
  refine ⟨fun ⟨hf₁, hf₂⟩ u _ v _ ↦ ?_, fun hsad ↦ ⟨?_, ?_⟩⟩
  · have hg₁ : gradient (fun w ↦ L w x₂) x₁ = 0 := by simp [gradient, hf₁]
    have hg₂ : gradient (fun w ↦ L x₁ w) x₂ = 0 := by simp [gradient, hf₂]
    have hmin := convexOn_univ_inner_gradient_le (hconv x₂) h₁ u
    have hmax := concaveOn_univ_sub_le_inner_gradient (hconc x₁) h₂ v
    rw [hg₁, inner_zero_left] at hmin
    rw [hg₂, inner_zero_left] at hmax
    linarith
  · have hmin : IsLocalMin (fun u ↦ L u x₂) x₁ :=
      Filter.Eventually.of_forall fun u ↦ hsad u (mem_univ u) x₂ (mem_univ x₂)
    exact hmin.fderiv_eq_zero
  · have hmax : IsLocalMax (fun v ↦ L x₁ v) x₂ :=
      Filter.Eventually.of_forall fun v ↦ hsad x₁ (mem_univ x₁) v (mem_univ v)
    exact hmax.fderiv_eq_zero

/-- For any partially differentiable convex-concave payoff `L`, `saddleOperator L` is monotone on
the whole space `Set.univ`. -/
theorem isMonotoneOperatorOn_saddleOperator
    {L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun u ↦ L u y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun v ↦ L x v))
    (hdiff₁ : ∀ x y, DifferentiableAt ℝ (fun u ↦ L u y) x)
    (hdiff₂ : ∀ x y, DifferentiableAt ℝ (fun v ↦ L x v) y) :
    GameTheory.IsMonotoneOperatorOn Set.univ (saddleOperator L) := by
  intro z _ w _
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ :
      ∃ p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂),
        prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 p) = z :=
    ⟨((prodEuclidEquiv d₁ d₂).symm z).ofLp, (prodEuclidEquiv d₁ d₂).apply_symm_apply z⟩
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ :
      ∃ q : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂),
        prodEuclidEquiv d₁ d₂ (WithLp.toLp 2 q) = w :=
    ⟨((prodEuclidEquiv d₁ d₂).symm w).ofLp, (prodEuclidEquiv d₁ d₂).apply_symm_apply w⟩
  rw [saddleOperator_prodEuclidEquiv, saddleOperator_prodEuclidEquiv, ← map_sub, ← map_sub,
    (prodEuclidEquiv d₁ d₂).inner_map_map]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  have h₁ := convexOn_univ_inner_gradient_le (hconv x₂) (hdiff₁ x₁ x₂) y₁
  have h₂ := convexOn_univ_inner_gradient_le (hconv y₂) (hdiff₁ y₁ y₂) x₁
  have h₃ := concaveOn_univ_sub_le_inner_gradient (hconc x₁) (hdiff₂ x₁ x₂) y₂
  have h₄ := concaveOn_univ_sub_le_inner_gradient (hconc y₁) (hdiff₂ y₁ y₂) x₂
  have hlin₁ :
      inner ℝ (gradient (fun u ↦ L u x₂) x₁ - gradient (fun u ↦ L u y₂) y₁) (x₁ - y₁) =
        -inner ℝ (gradient (fun u ↦ L u x₂) x₁) (y₁ - x₁) -
          inner ℝ (gradient (fun u ↦ L u y₂) y₁) (x₁ - y₁) := by
    rw [inner_sub_left, show y₁ - x₁ = -(x₁ - y₁) by abel, inner_neg_right]
    ring
  have hlin₂ :
      inner ℝ (-gradient (fun v ↦ L x₁ v) x₂ - -gradient (fun v ↦ L y₁ v) y₂) (x₂ - y₂) =
        inner ℝ (gradient (fun v ↦ L x₁ v) x₂) (y₂ - x₂) +
          inner ℝ (gradient (fun v ↦ L y₁ v) y₂) (x₂ - y₂) := by
    rw [inner_sub_left, inner_neg_left, inner_neg_left,
      show y₂ - x₂ = -(x₂ - y₂) by abel, inner_neg_right]
    ring
  linarith

end VariationalInequalityExamples

/-! ### 2. Operator Regularity Assumptions -/

section OperatorAssumptions

variable {d d₁ d₂ : ℕ}

/-- Nonemptiness and norm boundedness of a variational inequality solution `xStar ∈ viSolutions V`
with `‖xStar‖ ≤ R`. -/
def HasBoundedSolution (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ) : Prop :=
  ∃ xStar ∈ viSolutions V, ‖xStar‖ ≤ R

/-- Definitional unfolding of `HasBoundedSolution`. -/
theorem hasBoundedSolution_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    HasBoundedSolution V R = (∃ xStar ∈ viSolutions V, ‖xStar‖ ≤ R) := by
  rfl

@[simp, grind =]
theorem hasBoundedSolution_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {R : ℝ} :
    HasBoundedSolution V R ↔ ∃ xStar ∈ viSolutions V, ‖xStar‖ ≤ R := by
  rfl

/-- Any radius bound `R` witnessing `HasBoundedSolution V R` is nonnegative. -/
theorem HasBoundedSolution.nonneg {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (h : HasBoundedSolution V R) : 0 ≤ R := by
  obtain ⟨xStar, -, hx⟩ := h
  exact (norm_nonneg xStar).trans hx

/-- `HasBoundedSolution V R` implies that `viSolutions V` is nonempty. -/
theorem HasBoundedSolution.nonempty {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (h : HasBoundedSolution V R) : (viSolutions V).Nonempty := by
  obtain ⟨xStar, hx, -⟩ := h
  exact ⟨xStar, hx⟩

/-- `λ`-weak `μ`-quasi-strong monotonicity of an operator `V` anchored at a solution
`xStar ∈ viSolutions V`, with `0 < mu`, `0 ≤ lam`, and
`mu * ‖x - xStar‖ ^ 2 - lam ≤ inner ℝ (V x) (x - xStar)` for all `x`. -/
def IsWQSM (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (mu lam : ℝ) : Prop :=
  xStar ∈ viSolutions V ∧ 0 < mu ∧ 0 ≤ lam ∧
    ∀ x, mu * ‖x - xStar‖ ^ 2 - lam ≤ inner ℝ (V x) (x - xStar)

/-- Definitional unfolding of `IsWQSM`. -/
theorem isWQSM_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (mu lam : ℝ) :
    IsWQSM V xStar mu lam =
      (xStar ∈ viSolutions V ∧ 0 < mu ∧ 0 ≤ lam ∧
        ∀ x, mu * ‖x - xStar‖ ^ 2 - lam ≤ inner ℝ (V x) (x - xStar)) := by
  rfl

@[simp, grind =]
theorem isWQSM_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} :
    IsWQSM V xStar mu lam ↔
      xStar ∈ viSolutions V ∧ 0 < mu ∧ 0 ≤ lam ∧
        ∀ x, mu * ‖x - xStar‖ ^ 2 - lam ≤ inner ℝ (V x) (x - xStar) := by
  rfl

/-- Anchor membership projection of `IsWQSM`. -/
theorem IsWQSM.mem_viSolutions {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam) :
    xStar ∈ viSolutions V :=
  h.1

/-- Positivity of the quasi-strong monotonicity modulus `mu`. -/
theorem IsWQSM.mu_pos {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam) :
    0 < mu :=
  h.2.1

/-- Nonnegativity of the shift parameter `lam`. -/
theorem IsWQSM.lam_nonneg {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam) :
    0 ≤ lam :=
  h.2.2.1

/-- Pointwise quasi-strong monotonicity lower bound of `IsWQSM`. -/
theorem IsWQSM.bound {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    mu * ‖x - xStar‖ ^ 2 - lam ≤ inner ℝ (V x) (x - xStar) :=
  h.2.2.2 x

/-- Under `IsWQSM V xStar mu lam`, every solution `x ∈ viSolutions V` satisfies
`‖x - xStar‖ ^ 2 ≤ lam / mu`. -/
theorem IsWQSM.norm_sub_sq_le_of_mem_viSolutions
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam)
    (hx : x ∈ viSolutions V) :
    ‖x - xStar‖ ^ 2 ≤ lam / mu := by
  have hb := h.bound x
  rw [mem_viSolutions_iff.mp hx, inner_zero_left] at hb
  exact (le_div_iff₀' h.mu_pos).mpr (by linarith)

/-- Under `IsWQSM V xStar mu lam`, the solution set `viSolutions V` is contained in the closed ball
of radius `Real.sqrt (lam / mu)` centered at `xStar`. -/
theorem IsWQSM.viSolutions_subset_closedBall
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam) :
    viSolutions V ⊆ Metric.closedBall xStar (Real.sqrt (lam / mu)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - xStar))]
  exact Real.sqrt_le_sqrt (h.norm_sub_sq_le_of_mem_viSolutions hx)

/-- Under `IsWQSM V xStar mu lam`, any two solutions `x₁, x₂ ∈ viSolutions V` satisfy the sharp
pairwise diameter bound `‖x₁ - x₂‖ ^ 2 ≤ 4 * (lam / mu)`. -/
theorem IsWQSM.norm_sub_sq_le_four_mul
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar x₁ x₂ : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (h : IsWQSM V xStar mu lam)
    (hx₁ : x₁ ∈ viSolutions V) (hx₂ : x₂ ∈ viSolutions V) :
    ‖x₁ - x₂‖ ^ 2 ≤ 4 * (lam / mu) := by
  have h₁ := h.norm_sub_sq_le_of_mem_viSolutions hx₁
  have h₂ := h.norm_sub_sq_le_of_mem_viSolutions hx₂
  have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - xStar‖ + ‖x₂ - xStar‖ := by
    calc ‖x₁ - x₂‖ = ‖(x₁ - xStar) - (x₂ - xStar)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x₁ - xStar‖ + ‖x₂ - xStar‖ := norm_sub_le _ _
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ (‖x₁ - xStar‖ + ‖x₂ - xStar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x₁ - xStar‖ - ‖x₂ - xStar‖)]

/-- When `lam = 0`, `IsWQSM V xStar mu 0` forces `xStar` to be the unique solution of `V x = 0`. -/
theorem IsWQSM.viSolutions_eq_singleton_of_lam_zero
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu : ℝ} (h : IsWQSM V xStar mu 0) :
    viSolutions V = {xStar} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsq := h.norm_sub_sq_le_of_mem_viSolutions hx
    rw [zero_div] at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - xStar)]))
  · rw [mem_singleton_iff.mp hx]
    exact h.mem_viSolutions

/-- Linear growth assumption `‖V x‖ ≤ L * (1 + ‖x‖)` with `0 < L`. -/
def HasLinearGrowth (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x, ‖V x‖ ≤ L * (1 + ‖x‖)

/-- Definitional unfolding of `HasLinearGrowth`. -/
theorem hasLinearGrowth_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    HasLinearGrowth V L = (0 < L ∧ ∀ x, ‖V x‖ ≤ L * (1 + ‖x‖)) := by
  rfl

@[simp, grind =]
theorem hasLinearGrowth_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} :
    HasLinearGrowth V L ↔ 0 < L ∧ ∀ x, ‖V x‖ ≤ L * (1 + ‖x‖) := by
  rfl

/-- Positivity of the linear-growth constant `L`. -/
theorem HasLinearGrowth.pos {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (h : HasLinearGrowth V L) : 0 < L :=
  h.1

/-- Pointwise linear-growth bound of `HasLinearGrowth`. -/
theorem HasLinearGrowth.bound {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (h : HasLinearGrowth V L) (x : EuclideanSpace ℝ (Fin d)) : ‖V x‖ ≤ L * (1 + ‖x‖) :=
  h.2 x

/-- Global `ell`-Lipschitz continuity assumption `‖V y - V x‖ ≤ ell * ‖y - x‖` with `0 < ell`. -/
def IsLipschitzOp (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ell : ℝ) : Prop :=
  0 < ell ∧ ∀ x y, ‖V y - V x‖ ≤ ell * ‖y - x‖

/-- Definitional unfolding of `IsLipschitzOp`. -/
theorem isLipschitzOp_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ell : ℝ) :
    IsLipschitzOp V ell = (0 < ell ∧ ∀ x y, ‖V y - V x‖ ≤ ell * ‖y - x‖) := by
  rfl

@[simp, grind =]
theorem isLipschitzOp_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ell : ℝ} :
    IsLipschitzOp V ell ↔ 0 < ell ∧ ∀ x y, ‖V y - V x‖ ≤ ell * ‖y - x‖ := by
  rfl

/-- Positivity of the Lipschitz constant `ell`. -/
theorem IsLipschitzOp.pos {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ell : ℝ}
    (h : IsLipschitzOp V ell) : 0 < ell :=
  h.1

/-- Pointwise Lipschitz bound of `IsLipschitzOp`. -/
theorem IsLipschitzOp.bound {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ell : ℝ}
    (h : IsLipschitzOp V ell) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖V y - V x‖ ≤ ell * ‖y - x‖ :=
  h.2 x y

/-- Bridge from `IsLipschitzOp V ell` to Mathlib's `LipschitzWith`. -/
theorem IsLipschitzOp.lipschitzWith {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell : ℝ} (h : IsLipschitzOp V ell) :
    LipschitzWith (Real.toNNReal ell) V :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal ell h.pos.le] using h.bound y x

/-- Every `IsLipschitzOp` operator is continuous. -/
theorem IsLipschitzOp.continuous {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell : ℝ} (h : IsLipschitzOp V ell) : Continuous V :=
  h.lipschitzWith.continuous

/-- Every `IsLipschitzOp V ell` operator has linear growth with constant `max ell (‖V 0‖ + 1)`. -/
theorem IsLipschitzOp.hasLinearGrowth {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell : ℝ} (h : IsLipschitzOp V ell) :
    HasLinearGrowth V (max ell (‖V 0‖ + 1)) := by
  refine ⟨lt_of_lt_of_le h.pos (le_max_left _ _), fun x ↦ ?_⟩
  have h1 : ‖V x‖ ≤ ‖V x - V 0‖ + ‖V 0‖ := by
    simpa using norm_add_le (V x - V 0) (V 0)
  have h2 : ‖V x - V 0‖ ≤ ell * ‖x‖ := by
    simpa using h.bound 0 x
  have hM₁ : ell ≤ max ell (‖V 0‖ + 1) := le_max_left _ _
  have hM₂ : ‖V 0‖ ≤ max ell (‖V 0‖ + 1) := by linarith [le_max_right ell (‖V 0‖ + 1)]
  nlinarith [norm_nonneg x]

/-- Global operator monotonicity `0 ≤ inner ℝ (V x - V y) (x - y)` on
`EuclideanSpace ℝ (Fin d)`. -/
def IsMonotoneOp (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  GameTheory.IsMonotoneOperatorOn Set.univ V

/-- Definitional unfolding of `IsMonotoneOp`. -/
theorem isMonotoneOp_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMonotoneOp V = GameTheory.IsMonotoneOperatorOn Set.univ V := by
  rfl

@[simp, grind =]
theorem isMonotoneOp_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsMonotoneOp V ↔ ∀ x y, 0 ≤ inner ℝ (V x - V y) (x - y) := by
  simp [IsMonotoneOp]

/-- Monotonicity of `saddleOperator L` packaged as `IsMonotoneOp`. -/
theorem isMonotoneOp_saddleOperator
    {L : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun u ↦ L u y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun v ↦ L x v))
    (hdiff₁ : ∀ x y, DifferentiableAt ℝ (fun u ↦ L u y) x)
    (hdiff₂ : ∀ x y, DifferentiableAt ℝ (fun v ↦ L x v) y) :
    IsMonotoneOp (saddleOperator L) :=
  isMonotoneOperatorOn_saddleOperator hconv hconc hdiff₁ hdiff₂

/-- One-dimensional soft-thresholding witness showing that under `HasBoundedSolution`, `IsWQSM`,
`IsLipschitzOp`, `HasLinearGrowth`, and `IsMonotoneOp`, two solutions `x₁, x₂ ∈ viSolutions V` can
satisfy `‖x₁ - x₂‖ ^ 2 = 4 * (lam / mu) > lam / mu`. -/
theorem exists_isWQSM_norm_sub_sq_gt_div :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar x₁ x₂ : EuclideanSpace ℝ (Fin 1)) (R mu lam : ℝ),
      HasBoundedSolution V R ∧ IsWQSM V xStar mu lam ∧ IsLipschitzOp V 1 ∧
        HasLinearGrowth V 1 ∧ IsMonotoneOp V ∧
        x₁ ∈ viSolutions V ∧ x₂ ∈ viSolutions V ∧ lam / mu < ‖x₁ - x₂‖ ^ 2 := by
  let s : ℝ → ℝ := fun t ↦ max (t - 1) (min (t + 1) 0)
  let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 fun _ ↦ s (x 0)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hnorm1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hinner1 : ∀ x y : EuclideanSpace ℝ (Fin 1), inner ℝ x y = x 0 * y 0 := fun x y ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hs_lip : ∀ a b : ℝ, |s b - s a| ≤ |b - a| := fun a b ↦ by
    simp only [s, max_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (b - a), neg_abs_le (b - a)]
  have hs_mono : ∀ a b : ℝ, 0 ≤ (s a - s b) * (a - b) := fun a b ↦ by
    simp only [s, max_def, min_def]
    split_ifs <;> nlinarith [sq_nonneg (a - b)]
  have hs_wqsm : ∀ t : ℝ, (1 / 2 : ℝ) * t ^ 2 - 1 / 2 ≤ s t * t := fun t ↦ by
    simp only [s, max_def, min_def]
    split_ifs <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  have hV0 : V 0 = 0 := by
    ext i; fin_cases i
    change max ((0 : ℝ) - 1) (min (0 + 1) 0) = 0
    norm_num
  have hVe : V e₀ = 0 := by
    ext i; fin_cases i
    have he : e₀ 0 = 1 := by simp [e₀]
    change max (e₀ 0 - 1) (min (e₀ 0 + 1) 0) = 0
    rw [he]; norm_num
  have hVne : V (-e₀) = 0 := by
    ext i; fin_cases i
    have he : (-e₀) 0 = -1 := by simp [e₀]
    change max ((-e₀) 0 - 1) (min ((-e₀) 0 + 1) 0) = 0
    rw [he]; norm_num
  refine ⟨V, 0, e₀, -e₀, 0, 1 / 2, 1 / 2, ⟨0, hV0, by simp⟩, ?_, ?_, ?_, ?_, hVe, hVne, ?_⟩
  · refine ⟨hV0, by norm_num, by norm_num, fun x ↦ ?_⟩
    rw [sub_zero, hnorm1, sq_abs, hinner1]
    exact hs_wqsm (x 0)
  · refine ⟨one_pos, fun x y ↦ ?_⟩
    rw [one_mul, hnorm1, hnorm1]
    exact hs_lip (x 0) (y 0)
  · refine ⟨one_pos, fun x ↦ ?_⟩
    rw [one_mul, hnorm1, hnorm1]
    have h0 := hs_lip 0 (x 0)
    have hs0 : s 0 = 0 := by simp [s]
    have hle : |s (x 0)| ≤ |x 0| := by simpa [hs0] using h0
    linarith
  · rw [isMonotoneOp_iff]
    intro x y
    rw [hinner1]
    exact hs_mono (x 0) (y 0)
  · have hdiff : (e₀ - -e₀) 0 = 2 := by simp [e₀]; norm_num
    rw [hnorm1, hdiff]
    norm_num

end OperatorAssumptions

end Papers.arxiv_2306_16502
