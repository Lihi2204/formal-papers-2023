module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren,
   "A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
   Dynamics", arXiv:2307.07318, https://arxiv.org/abs/2307.07318. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.OptimisticGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Saddle-Point Variational Formulations and Componentwise OGDA / EG Iterations

Variational inequality characterization of constrained convex-concave saddle points (`\eqref{1}`,
`\eqref{1a}`), block-Lipschitz properties of bilinear saddle functions (Assumptions 2–3), and
componentwise primal-dual optimistic gradient (`\eqref{d1}`–`\eqref{d2}`) and extragradient
(`\eqref{g1}`–`\eqref{g3}`) algorithms with their exact $\ell^2$-product identifications
(`arXiv:2307.07318`, Section II.B and Section III.A–B).

## Main declarations

- **Section II.B (`Papers.arxiv_2307_07318`)**: `saddleOperator`, `saddleOperator_def`,
  `saddleOperator_fst`, `saddleOperator_snd`, `isSaddlePointOn_iff_saddleOperator_vi`,
  `isSaddlePointOn_iff_inner_gradient_nonneg`, `bilinearSaddleObj`, `bilinearSaddleObj_def`,
  `bilinearSaddleObj_eq_dotProduct`, `convexOn_bilinearSaddleObj_fst`,
  `concaveOn_bilinearSaddleObj_snd`, `differentiableAt_bilinearSaddleObj_fst`,
  `differentiableAt_bilinearSaddleObj_snd`, `gradient_bilinearSaddleObj_fst`,
  `gradient_bilinearSaddleObj_snd`, `norm_gradient_bilinearSaddleObj_fst_sub_fst_eq_zero`,
  `norm_gradient_bilinearSaddleObj_snd_sub_snd_eq_zero`,
  `norm_gradient_bilinearSaddleObj_fst_sub_snd_le`,
  `norm_gradient_bilinearSaddleObj_snd_sub_fst_le`, `norm_saddleOperator_bilinearSaddleObj_sub_le`.
- **Section III.A–B (`Papers.arxiv_2307_07318`)**: `primalDualOgdaPair`, `primalDualOgdaPair_def`,
  `primalDualOgdaX`, `primalDualOgdaX_def`, `primalDualOgdaY`, `primalDualOgdaY_def`,
  `primalDualOgdaX_zero`, `primalDualOgdaY_zero`, `primalDualOgdaX_one`, `primalDualOgdaY_one`,
  `primalDualOgdaX_succ_succ`, `primalDualOgdaY_succ_succ`, `primalDualOgdaX_mem_of_pos`,
  `primalDualOgdaY_mem_of_pos`, `primalDualOgdaX_mem`, `primalDualOgdaY_mem`,
  `primalDualOgdaPair_eq_optimisticGradPairSeq`, `primalDualOgdaX_eq_optimisticGradSeq_fst`,
  `primalDualOgdaY_eq_optimisticGradSeq_snd`, `primalDualEgPair`, `primalDualEgPair_def`,
  `primalDualEgX`, `primalDualEgX_def`, `primalDualEgY`, `primalDualEgY_def`, `primalDualEgMidX`,
  `primalDualEgMidX_def`, `primalDualEgMidY`, `primalDualEgMidY_def`, `primalDualEgX_zero`,
  `primalDualEgY_zero`, `primalDualEgX_succ`, `primalDualEgY_succ`, `primalDualEgX_mem_of_pos`,
  `primalDualEgY_mem_of_pos`, `primalDualEgX_mem`, `primalDualEgY_mem`, `primalDualEgMidX_mem`,
  `primalDualEgMidY_mem`, `toLp_primalDualEgPair_eq_extragradientSeq`,
  `primalDualEgX_eq_extragradientSeq_fst`, `primalDualEgY_eq_extragradientSeq_snd`,
  `primalDualEgMidX_eq_extragradientMidSeq_fst`, `primalDualEgMidY_eq_extragradientMidSeq_snd`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`): Section II.B (`\eqref{1}`,
`\eqref{1a}`, Assumptions 2–3, lines 331–352) and Section III.A–B (`\eqref{d1}`, `\eqref{d2}`,
`\eqref{g1}`–`\eqref{g3}`, lines 362–414).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2307_07318

/-! ### Section II.B — Saddle-Point Operator, Variational Inequality, and Bilinear Property -/

section SaddleOperatorSection

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Monotone saddle-point gradient operator `z ↦ (∇_x f(z.1, z.2), -∇_y f(z.1, z.2))`. -/
noncomputable def saddleOperator (f : E₁ → E₂ → ℝ) : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) :=
  saddleGradOp (fun x y ↦ ∇ (fun x' ↦ f x' y) x) (fun x y ↦ ∇ (fun y' ↦ f x y') y)
/-- Definitional unfolding of `Optimization.saddleOperator`. -/
theorem saddleOperator_def (f : E₁ → E₂ → ℝ) : saddleOperator f =
    saddleGradOp (fun x y ↦ ∇ (fun x' ↦ f x' y) x) (fun x y ↦ ∇ (fun y' ↦ f x y') y) := rfl
@[simp, grind =] theorem saddleOperator_fst (f : E₁ → E₂ → ℝ) (z : WithLp 2 (E₁ × E₂)) :
    (saddleOperator f z).fst = ∇ (fun x' ↦ f x' z.snd) z.fst := rfl
@[simp, grind =] theorem saddleOperator_snd (f : E₁ → E₂ → ℝ) (z : WithLp 2 (E₁ × E₂)) :
    (saddleOperator f z).snd = -∇ (fun y' ↦ f z.fst y') z.snd := rfl

/-- Variational inequality characterization of convex-concave saddle points on `X × Y`. -/
theorem isSaddlePointOn_iff_saddleOperator_vi {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    {xStar : E₁} {yStar : E₂} (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : DifferentiableAt ℝ (fun x ↦ f x yStar) xStar)
    (hdy : DifferentiableAt ℝ (fun y ↦ f xStar y) yStar) :
    IsSaddlePointOn X Y f xStar yStar ↔ GameTheory.IsVariationalInequalitySol (prodSetLp X Y)
      (saddleOperator f) (WithLp.toLp 2 (xStar, yStar)) :=
  isSaddlePointOn_iff_isVariationalInequalitySol (hconv yStar hyStar).1 (hconc xStar hxStar).1
    hxStar hyStar hconv hconc
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hdx.hasGradientAt)
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hdy.hasGradientAt)

/-- Explicit inner-product variational inequality optimality condition `\eqref{1a}`. -/
theorem isSaddlePointOn_iff_inner_gradient_nonneg {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    {xStar : E₁} {yStar : E₂} (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : DifferentiableAt ℝ (fun x ↦ f x yStar) xStar)
    (hdy : DifferentiableAt ℝ (fun y ↦ f xStar y) yStar) :
    IsSaddlePointOn X Y f xStar yStar ↔ ∀ x ∈ X, ∀ y ∈ Y,
      0 ≤ ⟪∇ (fun x' ↦ f x' yStar) xStar, x - xStar⟫_ℝ -
        ⟪∇ (fun y' ↦ f xStar y') yStar, y - yStar⟫_ℝ := by
  rw [isSaddlePointOn_iff_saddleOperator_vi hxStar hyStar hconv hconc hdx hdy]; constructor
  · intro hvi x hx y hy; have h := hvi.2 (WithLp.toLp 2 (x, y)) ⟨hx, hy⟩
    rw [WithLp.prod_inner_apply] at h; simpa [WithLp.sub_fst, WithLp.sub_snd, saddleOperator_fst,
      saddleOperator_snd, inner_neg_left, sub_eq_add_neg] using h
  · intro hfor; refine ⟨⟨hxStar, hyStar⟩, fun w hw ↦ ?_⟩; rw [WithLp.prod_inner_apply]
    simpa [WithLp.sub_fst, WithLp.sub_snd, saddleOperator_fst, saddleOperator_snd, inner_neg_left,
      sub_eq_add_neg] using hfor w.fst hw.1 w.snd hw.2

end SaddleOperatorSection

section BilinearProperty

/-- Bilinear saddle-point objective `(x, y) ↦ ⟪x, Matrix.toEuclideanLin B y⟫_ℝ`. -/
noncomputable def bilinearSaddleObj {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪x, Matrix.toEuclideanLin B y⟫_ℝ
/-- Definitional unfolding of `Optimization.bilinearSaddleObj`. -/
theorem bilinearSaddleObj_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    bilinearSaddleObj B x y = ⟪x, Matrix.toEuclideanLin B y⟫_ℝ := rfl
/-- Dot-product matrix representation `x ⬝ᵥ (B *ᵥ y)` of `Optimization.bilinearSaddleObj`. -/
theorem bilinearSaddleObj_eq_dotProduct {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    bilinearSaddleObj B x y = dotProduct (WithLp.ofLp x) (B.mulVec (WithLp.ofLp y)) := by
  rw [bilinearSaddleObj, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
/-- Convexity of `x ↦ bilinearSaddleObj B x y` on any convex set `X`. -/
theorem convexOn_bilinearSaddleObj_fst {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X) (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ X (fun x ↦ bilinearSaddleObj B x y) :=
  ⟨hX, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [bilinearSaddleObj_def, inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]⟩
/-- Concavity of `y ↦ bilinearSaddleObj B x y` on any convex set `Y`. -/
theorem concaveOn_bilinearSaddleObj_snd {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : Convex ℝ Y) :
    ConcaveOn ℝ Y (fun y ↦ bilinearSaddleObj B x y) :=
  ⟨hY, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [bilinearSaddleObj_def, map_add, map_smul,
    inner_add_right, real_inner_smul_right, smul_eq_mul, le_refl]⟩
private lemma hasGradientAt_bilinearSaddleObj_fst {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun x' ↦ bilinearSaddleObj B x' y) (Matrix.toEuclideanLin B y) x := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have heq : (fun x' ↦ bilinearSaddleObj B x' y) = fun x' ↦ innerSL ℝ (Matrix.toEuclideanLin B y) x'
    := by ext x'; rw [bilinearSaddleObj_def, innerSL_apply_apply, real_inner_comm]
  rw [heq]; exact (innerSL ℝ (Matrix.toEuclideanLin B y)).hasFDerivAt
private lemma hasGradientAt_bilinearSaddleObj_snd {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y' ↦ bilinearSaddleObj B x y') (Matrix.toEuclideanLin B.transpose x) y := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have heq : (fun y' ↦ bilinearSaddleObj B x y') =
      fun y' ↦ innerSL ℝ (Matrix.toEuclideanLin B.transpose x) y' := by
    ext y'; rw [bilinearSaddleObj_def, innerSL_apply_apply]
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
    change ⟪x, Matrix.toEuclideanLin B y'⟫_ℝ = _ at *
    have hconj : B.conjTranspose = B.transpose := rfl
    rw [hconj] at hadj; rw [hadj, LinearMap.adjoint_inner_left, real_inner_comm]
  rw [heq]; exact (innerSL ℝ (Matrix.toEuclideanLin B.transpose x)).hasFDerivAt
/-- Differentiability of `x' ↦ bilinearSaddleObj B x' y`. -/
theorem differentiableAt_bilinearSaddleObj_fst {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (fun x' ↦ bilinearSaddleObj B x' y) x :=
  (hasGradientAt_bilinearSaddleObj_fst B x y).differentiableAt
/-- Differentiability of `y' ↦ bilinearSaddleObj B x y'`. -/
theorem differentiableAt_bilinearSaddleObj_snd {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (fun y' ↦ bilinearSaddleObj B x y') y :=
  (hasGradientAt_bilinearSaddleObj_snd B x y).differentiableAt
/-- Partial primal gradient `∇_x (x ↦ ⟪x, B y⟫) = B y`. -/
theorem gradient_bilinearSaddleObj_fst {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun x' ↦ bilinearSaddleObj B x' y) x = Matrix.toEuclideanLin B y :=
  (hasGradientAt_bilinearSaddleObj_fst B x y).gradient
/-- Partial dual gradient `∇_y (y ↦ ⟪x, B y⟫) = Bᵀ x`. -/
theorem gradient_bilinearSaddleObj_snd {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun y' ↦ bilinearSaddleObj B x y') y = Matrix.toEuclideanLin B.transpose x :=
  (hasGradientAt_bilinearSaddleObj_snd B x y).gradient
/-- For `bilinearSaddleObj B`, `∇_x f(·, y)` has Lipschitz constant `0` in `x` (`l_{xx} = 0`). -/
theorem norm_gradient_bilinearSaddleObj_fst_sub_fst_eq_zero {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖∇ (fun x' ↦ bilinearSaddleObj B x' y) x₁ - ∇ (fun x' ↦ bilinearSaddleObj B x' y) x₂‖ = 0 :=
  by rw [gradient_bilinearSaddleObj_fst, gradient_bilinearSaddleObj_fst, sub_self, norm_zero]
/-- For `bilinearSaddleObj B`, `∇_y f(x, ·)` has Lipschitz constant `0` in `y` (`l_{yy} = 0`). -/
theorem norm_gradient_bilinearSaddleObj_snd_sub_snd_eq_zero {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ‖∇ (fun y' ↦ bilinearSaddleObj B x y') y₁ - ∇ (fun y' ↦ bilinearSaddleObj B x y') y₂‖ = 0 :=
  by rw [gradient_bilinearSaddleObj_snd, gradient_bilinearSaddleObj_snd, sub_self, norm_zero]
/-- Cross-variable Lipschitz bound `l_{xy} = ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖`. -/
theorem norm_gradient_bilinearSaddleObj_fst_sub_snd_le {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ‖∇ (fun x' ↦ bilinearSaddleObj B x' y₁) x - ∇ (fun x' ↦ bilinearSaddleObj B x' y₂) x‖ ≤
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖y₁ - y₂‖ := by
  rw [gradient_bilinearSaddleObj_fst, gradient_bilinearSaddleObj_fst, ← map_sub]
  exact (Matrix.toEuclideanLin B).toContinuousLinearMap.le_opNorm (y₁ - y₂)
/-- Cross-variable Lipschitz bound `l_{yx} = ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖`. -/
theorem norm_gradient_bilinearSaddleObj_snd_sub_fst_le {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ‖∇ (fun y' ↦ bilinearSaddleObj B x₁ y') y - ∇ (fun y' ↦ bilinearSaddleObj B x₂ y') y‖ ≤
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖x₁ - x₂‖ := by
  rw [gradient_bilinearSaddleObj_snd, gradient_bilinearSaddleObj_snd, ← map_sub]
  have hnorm : ‖(Matrix.toEuclideanLin B.transpose).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
    have hadj : (Matrix.toEuclideanLin B.transpose).toContinuousLinearMap =
        ((Matrix.toEuclideanLin B).toContinuousLinearMap).adjoint := by
      have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
      have hconj : B.conjTranspose = B.transpose := rfl
      rw [hconj] at h; rw [h]; rfl
    rw [hadj, ContinuousLinearMap.adjoint.norm_map]
  rw [← hnorm]; exact (Matrix.toEuclideanLin B.transpose).toContinuousLinearMap.le_opNorm (x₁ - x₂)
/-- Joint Lipschitz bound for `saddleOperator (bilinearSaddleObj B)`. -/
theorem norm_saddleOperator_bilinearSaddleObj_sub_le {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ‖saddleOperator (bilinearSaddleObj B) z₁ - saddleOperator (bilinearSaddleObj B) z₂‖ ≤
      (2 * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖) * ‖z₁ - z₂‖ := by
  have h := norm_saddleGradOp_sub_le_global (lxx := 0)
    (lxy := ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖)
    (lyx := ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖) (lyy := 0)
    (fun x₁ x₂ y ↦ by rw [norm_gradient_bilinearSaddleObj_fst_sub_fst_eq_zero, zero_mul])
    (norm_gradient_bilinearSaddleObj_fst_sub_snd_le B)
    (norm_gradient_bilinearSaddleObj_snd_sub_fst_le B)
    (fun x y₁ y₂ ↦ by rw [norm_gradient_bilinearSaddleObj_snd_sub_snd_eq_zero, zero_mul]) z₁ z₂
  have hκ : saddleBlockLipConst 0 ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ 0 =
      2 * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
    rw [saddleBlockLipConst_def, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _),
      max_self]
  rwa [hκ] at h

end BilinearProperty

/-! ### Section III.A & III.B — Primal-Dual OGDA and EG Iterations -/

section PrimalDualAlgorithms

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable (X : Set E₁) (hneX : X.Nonempty) (hcompX : IsComplete X) (hconvX : Convex ℝ X)
  (Y : Set E₂) (hneY : Y.Nonempty) (hcompY : IsComplete Y) (hconvY : Convex ℝ Y)
  (f : E₁ → E₂ → ℝ) (α : ℝ)

/-- Auxiliary pair recurrence `((x_k, y_k), (x_{k-1}, y_{k-1}))` for componentwise OGDA. -/
noncomputable def primalDualOgdaPair (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    ℕ → (E₁ × E₂) × (E₁ × E₂)
  | 0 => ((x₀, y₀), (xPrev₀, yPrev₀))
  | k + 1 =>
      let p := primalDualOgdaPair x₀ xPrev₀ y₀ yPrev₀ k
      ((GameTheory.hilbertProjection X hneX hcompX hconvX (p.1.1 - α • ∇ (fun x' ↦ f x' p.1.2) p.1.1
          - α • (∇ (fun x' ↦ f x' p.1.2) p.1.1 - ∇ (fun x' ↦ f x' p.2.2) p.2.1)),
        GameTheory.hilbertProjection Y hneY hcompY hconvY (p.1.2 + α • ∇ (fun y' ↦ f p.1.1 y') p.1.2
          + α • (∇ (fun y' ↦ f p.1.1 y') p.1.2 - ∇ (fun y' ↦ f p.2.1 y') p.2.2))),
        (p.1.1, p.1.2))
/-- Definitional unfolding of `Optimization.primalDualOgdaPair`. -/
theorem primalDualOgdaPair_def (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) (k : ℕ) :
    primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k =
      match k with
      | 0 => ((x₀, y₀), (xPrev₀, yPrev₀))
      | m + 1 =>
          let p := primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀
            yPrev₀ m
          ((GameTheory.hilbertProjection X hneX hcompX hconvX (p.1.1 - α • ∇ (fun x' ↦ f x' p.1.2)
              p.1.1 - α • (∇ (fun x' ↦ f x' p.1.2) p.1.1 - ∇ (fun x' ↦ f x' p.2.2) p.2.1)),
            GameTheory.hilbertProjection Y hneY hcompY hconvY (p.1.2 + α • ∇ (fun y' ↦ f p.1.1 y')
              p.1.2 + α • (∇ (fun y' ↦ f p.1.1 y') p.1.2 - ∇ (fun y' ↦ f p.2.1 y') p.2.2))),
            (p.1.1, p.1.2)) := by cases k <;> rfl
/-- Primal sequence `x_k` generated by componentwise primal-dual OGDA. -/
noncomputable def primalDualOgdaX (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) (k : ℕ) : E₁ :=
  (primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k).1.1
/-- Definitional unfolding of `Optimization.primalDualOgdaX`. -/
theorem primalDualOgdaX_def (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ = fun k ↦
      (primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k).1.1
    := rfl
/-- Dual sequence `y_k` generated by componentwise primal-dual OGDA. -/
noncomputable def primalDualOgdaY (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) (k : ℕ) : E₂ :=
  (primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k).1.2
/-- Definitional unfolding of `Optimization.primalDualOgdaY`. -/
theorem primalDualOgdaY_def (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ = fun k ↦
      (primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k).1.2
    := rfl
@[simp, grind =] theorem primalDualOgdaX_zero (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ 0 = x₀ := rfl
@[simp, grind =] theorem primalDualOgdaY_zero (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ 0 = y₀ := rfl
/-- First-step update `x₁` of `Optimization.primalDualOgdaX`. -/
theorem primalDualOgdaX_one (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ 1 =
      GameTheory.hilbertProjection X hneX hcompX hconvX (x₀ - α • ∇ (fun x' ↦ f x' y₀) x₀ -
        α • (∇ (fun x' ↦ f x' y₀) x₀ - ∇ (fun x' ↦ f x' yPrev₀) xPrev₀)) := rfl
/-- First-step update `y₁` of `Optimization.primalDualOgdaY`. -/
theorem primalDualOgdaY_one (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ 1 =
      GameTheory.hilbertProjection Y hneY hcompY hconvY (y₀ + α • ∇ (fun y' ↦ f x₀ y') y₀ +
        α • (∇ (fun y' ↦ f x₀ y') y₀ - ∇ (fun y' ↦ f xPrev₀ y') yPrev₀)) := rfl
@[simp, grind =] theorem primalDualOgdaX_succ_succ (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) (k : ℕ) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 2) =
      GameTheory.hilbertProjection X hneX hcompX hconvX (primalDualOgdaX X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 1) - α • ∇ (fun x' ↦ f x' (primalDualOgdaY X
        hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 1))) (primalDualOgdaX X
        hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 1)) - α • (∇ (fun x' ↦
        f x' (primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀
        (k + 1))) (primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀
        (k + 1)) - ∇ (fun x' ↦ f x' (primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α
        x₀ xPrev₀ y₀ yPrev₀ k)) (primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀
        xPrev₀ y₀ yPrev₀ k))) := rfl
@[simp, grind =] theorem primalDualOgdaY_succ_succ (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) (k : ℕ) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 2) =
      GameTheory.hilbertProjection Y hneY hcompY hconvY (primalDualOgdaY X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 1) + α • ∇ (fun y' ↦ f (primalDualOgdaX X hneX
        hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 1)) y') (primalDualOgdaY X
        hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ (k + 1)) + α • (∇ (fun y' ↦
        f (primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀
        (k + 1)) y') (primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀
        yPrev₀ (k + 1)) - ∇ (fun y' ↦ f (primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY
        f α x₀ xPrev₀ y₀ yPrev₀ k) y') (primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY
        f α x₀ xPrev₀ y₀ yPrev₀ k))) := rfl
/-- Every positive-index primal iterate `primalDualOgdaX ... k` (`1 ≤ k`) belongs to `X`. -/
theorem primalDualOgdaX_mem_of_pos (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) {k : ℕ} (hk : 1 ≤ k) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k ∈ X :=
  let ⟨_, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  h ▸ GameTheory.hilbertProjection_mem X hneX hcompX hconvX _
/-- Every positive-index dual iterate `primalDualOgdaY ... k` (`1 ≤ k`) belongs to `Y`. -/
theorem primalDualOgdaY_mem_of_pos (x₀ xPrev₀ : E₁) (y₀ yPrev₀ : E₂) {k : ℕ} (hk : 1 ≤ k) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k ∈ Y :=
  let ⟨_, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  h ▸ GameTheory.hilbertProjection_mem Y hneY hcompY hconvY _
/-- Membership of `primalDualOgdaX ... k` in `X` when `x₀ ∈ X`. -/
theorem primalDualOgdaX_mem {x₀ : E₁} (hx₀ : x₀ ∈ X) (xPrev₀ : E₁) (y₀ yPrev₀ : E₂) (k : ℕ) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k ∈ X :=
  k.rec hx₀ fun m _ ↦ primalDualOgdaX_mem_of_pos X hneX hcompX hconvX Y hneY hcompY hconvY f α
    x₀ xPrev₀ y₀ yPrev₀ (Nat.succ_pos m)
/-- Membership of `primalDualOgdaY ... k` in `Y` when `y₀ ∈ Y`. -/
theorem primalDualOgdaY_mem (x₀ xPrev₀ : E₁) {y₀ : E₂} (hy₀ : y₀ ∈ Y) (yPrev₀ : E₂) (k : ℕ) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ xPrev₀ y₀ yPrev₀ k ∈ Y :=
  k.rec hy₀ fun m _ ↦ primalDualOgdaY_mem_of_pos X hneX hcompX hconvX Y hneY hcompY hconvY f α
    x₀ xPrev₀ y₀ yPrev₀ (Nat.succ_pos m)
/-- Equivalence between componentwise primal-dual OGDA (`xPrev₀ = x₀, yPrev₀ = y₀`) and
`Optimization.optimisticGradPairSeq` on `prodSetLp X Y`. -/
theorem primalDualOgdaPair_eq_optimisticGradPairSeq (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    let p := primalDualOgdaPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ x₀ y₀ y₀ k
    let q := optimisticGradPairSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
      (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
      (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k
    WithLp.toLp 2 p.1 = q.1 ∧ WithLp.toLp 2 p.2 = q.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ m hm =>
      obtain ⟨hm1, hm2⟩ := hm
      rw [optimisticGradPairSeq_def _ _ _ _ _ _ _ (m + 1)]
      dsimp only [primalDualOgdaPair]; refine ⟨?_, hm1⟩
      rw [optimisticGradStep_apply,
        hilbertProjection_prodSetLp hneX hcompX hconvX hneY hcompY hconvY]
      congr 1; refine Prod.ext ?_ ?_
      · simp only [WithLp.sub_fst, WithLp.smul_fst, saddleOperator_fst]; rw [← hm1, ← hm2]; rfl
      · simp only [WithLp.sub_snd, WithLp.smul_snd, saddleOperator_snd]
        rw [← hm1, ← hm2]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        congr 1; simp only [smul_neg, sub_neg_eq_add]; module
/-- Identification of `primalDualOgdaX` with `Optimization.optimisticGradSeq` on `prodSetLp X Y`. -/
theorem primalDualOgdaX_eq_optimisticGradSeq_fst (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualOgdaX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ x₀ y₀ y₀ k =
      (optimisticGradSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).fst := by
  simpa only [primalDualOgdaX_def, optimisticGradSeq_def, WithLp.toLp_fst] using congrArg
    (fun z : WithLp 2 (E₁ × E₂) ↦ z.fst) (primalDualOgdaPair_eq_optimisticGradPairSeq X hneX
      hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k).1
/-- Identification of `primalDualOgdaY` with `Optimization.optimisticGradSeq` on `prodSetLp X Y`. -/
theorem primalDualOgdaY_eq_optimisticGradSeq_snd (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualOgdaY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ x₀ y₀ y₀ k =
      (optimisticGradSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).snd := by
  simpa only [primalDualOgdaY_def, optimisticGradSeq_def, WithLp.toLp_snd] using congrArg
    (fun z : WithLp 2 (E₁ × E₂) ↦ z.snd) (primalDualOgdaPair_eq_optimisticGradPairSeq X hneX
      hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k).1
/-- Pair recurrence `(x_k, y_k)` for componentwise primal-dual extragradient (EG). -/
noncomputable def primalDualEgPair (x₀ : E₁) (y₀ : E₂) : ℕ → E₁ × E₂
  | 0 => (x₀, y₀)
  | k + 1 =>
      let p := primalDualEgPair x₀ y₀ k
      let xMid := GameTheory.hilbertProjection X hneX hcompX hconvX
        (p.1 - α • ∇ (fun x' ↦ f x' p.2) p.1)
      let yMid := GameTheory.hilbertProjection Y hneY hcompY hconvY
        (p.2 + α • ∇ (fun y' ↦ f p.1 y') p.2)
      (GameTheory.hilbertProjection X hneX hcompX hconvX (p.1 - α • ∇ (fun x' ↦ f x' yMid) xMid),
        GameTheory.hilbertProjection Y hneY hcompY hconvY (p.2 + α • ∇ (fun y' ↦ f xMid y') yMid))
/-- Definitional unfolding of `Optimization.primalDualEgPair`. -/
theorem primalDualEgPair_def (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      match k with
      | 0 => (x₀, y₀)
      | m + 1 =>
          let p := primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ m
          let xMid := GameTheory.hilbertProjection X hneX hcompX hconvX
            (p.1 - α • ∇ (fun x' ↦ f x' p.2) p.1)
          let yMid := GameTheory.hilbertProjection Y hneY hcompY hconvY
            (p.2 + α • ∇ (fun y' ↦ f p.1 y') p.2)
          (GameTheory.hilbertProjection X hneX hcompX hconvX
              (p.1 - α • ∇ (fun x' ↦ f x' yMid) xMid),
            GameTheory.hilbertProjection Y hneY hcompY hconvY
              (p.2 + α • ∇ (fun y' ↦ f xMid y') yMid)) := by cases k <;> rfl
/-- Primal sequence `x_k` generated by componentwise primal-dual EG. -/
noncomputable def primalDualEgX (x₀ : E₁) (y₀ : E₂) (k : ℕ) : E₁ :=
  (primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k).1
/-- Definitional unfolding of `Optimization.primalDualEgX`. -/
theorem primalDualEgX_def (x₀ : E₁) (y₀ : E₂) :
    primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ =
      fun k ↦ (primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k).1 := rfl
/-- Dual sequence `y_k` generated by componentwise primal-dual EG. -/
noncomputable def primalDualEgY (x₀ : E₁) (y₀ : E₂) (k : ℕ) : E₂ :=
  (primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k).2
/-- Definitional unfolding of `Optimization.primalDualEgY`. -/
theorem primalDualEgY_def (x₀ : E₁) (y₀ : E₂) :
    primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ =
      fun k ↦ (primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k).2 := rfl
/-- Primal midpoint sequence `x_{k+1/2}` generated by componentwise primal-dual EG. -/
noncomputable def primalDualEgMidX (x₀ : E₁) (y₀ : E₂) (k : ℕ) : E₁ :=
  GameTheory.hilbertProjection X hneX hcompX hconvX (primalDualEgX X hneX hcompX hconvX Y hneY
    hcompY hconvY f α x₀ y₀ k - α • ∇ (fun x' ↦ f x' (primalDualEgY X hneX hcompX hconvX Y hneY
    hcompY hconvY f α x₀ y₀ k)) (primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀
    y₀ k))
/-- Definitional unfolding of `Optimization.primalDualEgMidX`. -/
theorem primalDualEgMidX_def (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgMidX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      GameTheory.hilbertProjection X hneX hcompX hconvX (primalDualEgX X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k - α • ∇ (fun x' ↦ f x' (primalDualEgY X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k)) (primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀
        y₀ k)) := rfl
/-- Dual midpoint sequence `y_{k+1/2}` generated by componentwise primal-dual EG. -/
noncomputable def primalDualEgMidY (x₀ : E₁) (y₀ : E₂) (k : ℕ) : E₂ :=
  GameTheory.hilbertProjection Y hneY hcompY hconvY (primalDualEgY X hneX hcompX hconvX Y hneY
    hcompY hconvY f α x₀ y₀ k + α • ∇ (fun y' ↦ f (primalDualEgX X hneX hcompX hconvX Y hneY hcompY
    hconvY f α x₀ y₀ k) y') (primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k))
/-- Definitional unfolding of `Optimization.primalDualEgMidY`. -/
theorem primalDualEgMidY_def (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgMidY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      GameTheory.hilbertProjection Y hneY hcompY hconvY (primalDualEgY X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k + α • ∇ (fun y' ↦ f (primalDualEgX X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k) y') (primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α
        x₀ y₀ k)) := rfl
@[simp, grind =] theorem primalDualEgX_zero (x₀ : E₁) (y₀ : E₂) :
    primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ 0 = x₀ := rfl
@[simp, grind =] theorem primalDualEgY_zero (x₀ : E₁) (y₀ : E₂) :
    primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ 0 = y₀ := rfl
@[simp, grind =] theorem primalDualEgX_succ (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ (k + 1) =
      GameTheory.hilbertProjection X hneX hcompX hconvX (primalDualEgX X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k - α • ∇ (fun x' ↦ f x' (primalDualEgMidY X hneX hcompX hconvX Y
        hneY hcompY hconvY f α x₀ y₀ k)) (primalDualEgMidX X hneX hcompX hconvX Y hneY hcompY hconvY
        f α x₀ y₀ k)) := rfl
@[simp, grind =] theorem primalDualEgY_succ (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ (k + 1) =
      GameTheory.hilbertProjection Y hneY hcompY hconvY (primalDualEgY X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k + α • ∇ (fun y' ↦ f (primalDualEgMidX X hneX hcompX hconvX Y hneY
        hcompY hconvY f α x₀ y₀ k) y') (primalDualEgMidY X hneX hcompX hconvX Y hneY hcompY hconvY
        f α x₀ y₀ k)) := rfl
/-- Every positive-index primal iterate `primalDualEgX ... k` (`1 ≤ k`) belongs to `X`. -/
theorem primalDualEgX_mem_of_pos (x₀ : E₁) (y₀ : E₂) {k : ℕ} (hk : 1 ≤ k) :
    primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k ∈ X :=
  let ⟨_, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  h ▸ GameTheory.hilbertProjection_mem X hneX hcompX hconvX _
/-- Every positive-index dual iterate `primalDualEgY ... k` (`1 ≤ k`) belongs to `Y`. -/
theorem primalDualEgY_mem_of_pos (x₀ : E₁) (y₀ : E₂) {k : ℕ} (hk : 1 ≤ k) :
    primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k ∈ Y :=
  let ⟨_, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  h ▸ GameTheory.hilbertProjection_mem Y hneY hcompY hconvY _
/-- Membership of `primalDualEgX ... k` in `X` when `x₀ ∈ X`. -/
theorem primalDualEgX_mem {x₀ : E₁} (hx₀ : x₀ ∈ X) (y₀ : E₂) (k : ℕ) :
    primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k ∈ X :=
  k.rec hx₀ fun m _ ↦
    primalDualEgX_mem_of_pos X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ (Nat.succ_pos m)
/-- Membership of `primalDualEgY ... k` in `Y` when `y₀ ∈ Y`. -/
theorem primalDualEgY_mem (x₀ : E₁) {y₀ : E₂} (hy₀ : y₀ ∈ Y) (k : ℕ) :
    primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k ∈ Y :=
  k.rec hy₀ fun m _ ↦
    primalDualEgY_mem_of_pos X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ (Nat.succ_pos m)
/-- Every primal EG midpoint iterate `primalDualEgMidX ... k` belongs to `X`. -/
theorem primalDualEgMidX_mem (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgMidX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k ∈ X :=
  GameTheory.hilbertProjection_mem X hneX hcompX hconvX _
/-- Every dual EG midpoint iterate `primalDualEgMidY ... k` belongs to `Y`. -/
theorem primalDualEgMidY_mem (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgMidY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k ∈ Y :=
  GameTheory.hilbertProjection_mem Y hneY hcompY hconvY _
/-- Equivalence between componentwise primal-dual EG and `Optimization.extragradientSeq`. -/
theorem toLp_primalDualEgPair_eq_extragradientSeq (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    WithLp.toLp 2 (primalDualEgPair X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k) =
      extragradientSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k := by
  induction k with
  | zero => rfl
  | succ m hm =>
      rw [extragradientSeq_succ]; dsimp only [primalDualEgPair]
      rw [extragradientStep_apply, extragradientMid_apply, ← hm,
        hilbertProjection_prodSetLp hneX hcompX hconvX hneY hcompY hconvY,
        hilbertProjection_prodSetLp hneX hcompX hconvX hneY hcompY hconvY]
      congr 1; refine Prod.ext ?_ ?_ <;> simp [WithLp.sub_fst, WithLp.smul_fst, WithLp.sub_snd,
        WithLp.smul_snd, saddleOperator_fst, saddleOperator_snd, smul_neg, sub_neg_eq_add]
/-- Identification of `primalDualEgX` with `Optimization.extragradientSeq` on `prodSetLp X Y`. -/
theorem primalDualEgX_eq_extragradientSeq_fst (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      (extragradientSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).fst := by
  simpa only [primalDualEgX_def, WithLp.toLp_fst] using congrArg
    (fun z : WithLp 2 (E₁ × E₂) ↦ z.fst) (toLp_primalDualEgPair_eq_extragradientSeq X hneX hcompX
      hconvX Y hneY hcompY hconvY f α x₀ y₀ k)
/-- Identification of `primalDualEgY` with `Optimization.extragradientSeq` on `prodSetLp X Y`. -/
theorem primalDualEgY_eq_extragradientSeq_snd (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      (extragradientSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).snd := by
  simpa only [primalDualEgY_def, WithLp.toLp_snd] using congrArg
    (fun z : WithLp 2 (E₁ × E₂) ↦ z.snd) (toLp_primalDualEgPair_eq_extragradientSeq X hneX hcompX
      hconvX Y hneY hcompY hconvY f α x₀ y₀ k)
/-- Identification of `primalDualEgMidX` with `Optimization.extragradientMidSeq`. -/
theorem primalDualEgMidX_eq_extragradientMidSeq_fst (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgMidX X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      (extragradientMidSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).fst := by
  rw [extragradientMidSeq_apply, extragradientMid_apply,
    hilbertProjection_prodSetLp_fst hneX hcompX hconvX hneY hcompY hconvY, primalDualEgMidX_def,
    WithLp.sub_fst, WithLp.smul_fst, saddleOperator_fst, primalDualEgX_eq_extragradientSeq_fst,
    primalDualEgY_eq_extragradientSeq_snd]
/-- Identification of `primalDualEgMidY` with `Optimization.extragradientMidSeq`. -/
theorem primalDualEgMidY_eq_extragradientMidSeq_snd (x₀ : E₁) (y₀ : E₂) (k : ℕ) :
    primalDualEgMidY X hneX hcompX hconvX Y hneY hcompY hconvY f α x₀ y₀ k =
      (extragradientMidSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hcompX hcompY) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).snd := by
  rw [extragradientMidSeq_apply, extragradientMid_apply,
    hilbertProjection_prodSetLp_snd hneX hcompX hconvX hneY hcompY hconvY, primalDualEgMidY_def,
    WithLp.sub_snd, WithLp.smul_snd, saddleOperator_snd, primalDualEgX_eq_extragradientSeq_fst,
    primalDualEgY_eq_extragradientSeq_snd, smul_neg, sub_neg_eq_add]

end PrimalDualAlgorithms

end Papers.arxiv_2307_07318
