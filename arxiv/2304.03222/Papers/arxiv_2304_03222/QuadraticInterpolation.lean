module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_03222/README.md. -/

public import PaperLib.Analysis.Calculus.DomainTaylor

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quadratic Models, Poisedness, and Quadratic Interpolation on Euclidean Space

Quadratic model functions on `ℝⁿ`, their exact first- and second-order differential calculus,
poisedness of finite sample sets for quadratic interpolation, unique existence and properties of
the quadratic interpolation function, and 6-point poised and non-poised benchmark configurations
in `ℝ²`.

## Main declarations

* Quadratic functions and calculus: `quadraticEval`, `quadraticEval_def`,
  `quadraticEval_apply`, `quadraticEval_zero_right`,
  `quadraticEval_eq_dotProduct`, `quadraticEval_const`,
  `quadraticEval_affine`, `quadraticEval_add_of_isSymm`,
  `quadraticEval_toEuclideanCLM`, `quadraticEval_second_diff_of_isSymm`,
  `quadraticEval_second_diff_eq_dotProduct_of_isSymm`,
  `contDiff_quadraticEval`, `gradient_quadraticEval`,
  `gradient_quadraticEval_of_isSymm`, `hessianOperator_quadraticEval`,
  `hessianOperator_quadraticEval_of_isSymm`,
  `hessianMatrixWithin_univ_quadraticEval`,
  `hessianMatrixWithin_univ_quadraticEval_of_isSymm`.
* Poisedness for quadratic interpolation: `IsPoisedQuadraticInterp`,
  `isPoisedQuadraticInterp_def`, `isPoisedQuadraticInterp_iff`,
  `IsPoisedQuadraticInterp.card_eq`,
  `IsPoisedQuadraticInterp.eq_zero_of_forall_mem`,
  `isPoisedQuadraticInterp_iff_existsUnique_zero`,
  `isPoisedQuadraticInterp_translate_iff`,
  `isPoisedQuadraticInterp_translate_right_iff`,
  `isPoisedQuadraticInterp_sub_right_iff`,
  `isPoisedQuadraticInterp_map_isUnit_iff`.
* Symmetric matrix space and quadratic interpolation function:
  `symmMatrixSubmodule`, `symmMatrixSubmodule_def`,
  `mem_symmMatrixSubmodule_iff`, `symmMatrixUpperTriLinearEquiv`,
  `symmMatrixUpperTriLinearEquiv_apply`,
  `symmMatrixUpperTriLinearEquiv_symm_apply_of_le`, `card_upperTriIdx`,
  `finrank_symmMatrixSubmodule`, `finrank_quadParamSpace`,
  `existsUnique_quadraticEval_eq`,
  `isPoisedQuadraticInterp_iff_forall_existsUnique`,
  `quadInterpConst`, `quadInterpLin`, `quadInterpHess`,
  `quadInterpFun`, `quadInterpFun_def`,
  `quadInterpConst_of_not_isPoisedQuadraticInterp`,
  `quadInterpLin_of_not_isPoisedQuadraticInterp`,
  `quadInterpHess_of_not_isPoisedQuadraticInterp`,
  `quadInterpFun_of_not_isPoisedQuadraticInterp`,
  `isSymm_quadInterpHess`, `quadInterpFun_apply_of_mem`,
  `eq_quadInterp_of_isSymm_of_forall_mem`,
  `quadInterp_quadraticEval_of_isSymm`, `quadInterp_congr_on`,
  `quadInterpFun_congr_on`, `contDiff_quadInterpFun`,
  `gradient_quadInterpFun`, `hessianOperator_quadInterpFun`,
  `hessianMatrixWithin_univ_quadInterpFun`.
* Six-point benchmark sets in `ℝ²`: `unitCircleSixSet`,
  `card_unitCircleSixSet`,
  `not_isPoisedQuadraticInterp_unitCircleSixSet`,
  `originCrossDiagSixSet`, `card_originCrossDiagSixSet`,
  `isPoisedQuadraticInterp_originCrossDiagSixSet`.

## Source correspondence

From `main.tex`, Section 2:
* Lines 298–299 (quadratic, affine, and constant functions on `ℝⁿ`):
  `quadraticEval`, `quadraticEval_const`,
  `quadraticEval_affine`, `quadraticEval_second_diff_of_isSymm`,
  `gradient_quadraticEval_of_isSymm`,
  `hessianMatrixWithin_univ_quadraticEval_of_isSymm`.
* `\label{def:poisedqi}` and `\eqref{eq:poisedqisys}` (lines 301–308, poisedness for quadratic
  interpolation and affine invariance): `IsPoisedQuadraticInterp`,
  `isPoisedQuadraticInterp_iff_existsUnique_zero`,
  `isPoisedQuadraticInterp_translate_iff`,
  `isPoisedQuadraticInterp_map_isUnit_iff`.
* Line 309 (two 6-point benchmark sample sets in `ℝ²`): `unitCircleSixSet`,
  `not_isPoisedQuadraticInterp_unitCircleSixSet`,
  `originCrossDiagSixSet`,
  `isPoisedQuadraticInterp_originCrossDiagSixSet`.
* `\label{def:quadinterpolationfunc}` (lines 310–319, quadratic interpolation function `Q_f(Y)`):
  `existsUnique_quadraticEval_eq`, `quadInterpConst`,
  `quadInterpLin`, `quadInterpHess`, `quadInterpFun`,
  `isSymm_quadInterpHess`, `quadInterpFun_apply_of_mem`,
  `eq_quadInterp_of_isSymm_of_forall_mem`.

## Formalization Notes

None.
-/

@[expose] public section

open InnerProductSpace Set
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_03222

/-! ### 1. Quadratic functions and exact differential calculus -/

section QuadraticEval

/-- Evaluation of the quadratic function on `ℝⁿ` with constant term `α₀`, linear coefficient `α`,
and quadratic matrix `H`, given by `α₀ + ⟪α, x⟫_ℝ + (1 / 2) * ⟪Matrix.toEuclideanCLM H x, x⟫_ℝ`. -/
noncomputable def quadraticEval {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α₀ + ⟪α, x⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x, x⟫_ℝ

/-- Function-level definitional formula for `quadraticEval`. -/
theorem quadraticEval_def {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    quadraticEval α₀ α H =
      fun x ↦ α₀ + ⟪α, x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x, x⟫_ℝ :=
  rfl

/-- Pointwise evaluation formula for `quadraticEval`. -/
@[simp, grind =]
theorem quadraticEval_apply {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α H x =
      α₀ + ⟪α, x⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x, x⟫_ℝ :=
  rfl

/-- Evaluating a quadratic function at the origin recovers its constant term `α₀`. -/
theorem quadraticEval_zero_right {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    quadraticEval α₀ α H 0 = α₀ := by
  simp

/-- Coordinate dot-product representation of `quadraticEval`:
`quadraticEval α₀ α H x = α₀ + α ⬝ᵥ x + (1 / 2) * (x ⬝ᵥ (H *ᵥ x))`. -/
theorem quadraticEval_eq_dotProduct {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α H x =
      α₀ + α.ofLp ⬝ᵥ x.ofLp + (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) := by
  have hlin : ⟪α, x⟫_ℝ = α.ofLp ⬝ᵥ x.ofLp := by
    simpa using Matrix.inner_toEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) α x
  have hquad :
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x, x⟫_ℝ = x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) := by
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  rw [quadraticEval_apply, hlin, hquad]

/-- With zero linear and quadratic coefficients, `quadraticEval α₀ 0 0` is the constant `α₀`. -/
theorem quadraticEval_const {n : ℕ} (α₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ 0 0 x = α₀ := by
  simp

/-- With zero quadratic matrix, `quadraticEval α₀ α 0` reduces to the affine function
`x ↦ α₀ + ⟪α, x⟫_ℝ`. -/
theorem quadraticEval_affine {n : ℕ} (α₀ : ℝ) (α x : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α 0 x = α₀ + ⟪α, x⟫_ℝ := by
  simp

private lemma inner_toEuclideanCLM_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H u, v⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v, u⟫_ℝ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, hH.dotProduct_mulVec_comm,
    ← Matrix.inner_toEuclideanCLM, real_inner_comm]

private lemma adjoint_toEuclideanCLM {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H).adjoint =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Hᵀ := by
  change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Hᵀ
  rw [← map_star]
  simp [Matrix.star_eq_conjTranspose]

/-- Recentering expansion of `quadraticEval α₀ α H (x₀ + d)` around `x₀` when `H` is symmetric. -/
theorem quadraticEval_add_of_isSymm {n : ℕ} {α₀ : ℝ} {α : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (x₀ d : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α H (x₀ + d) =
      quadraticEval (quadraticEval α₀ α H x₀)
        (α + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x₀) H d := by
  have hsym :
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H d, x₀⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x₀, d⟫_ℝ :=
    inner_toEuclideanCLM_symm hH d x₀
  simp only [quadraticEval_apply, map_add, inner_add_left, inner_add_right, hsym]
  ring

/-- Pullback of `quadraticEval` along a linear map `Matrix.toEuclideanCLM N`: the linear
coefficient transforms via `Nᵀ` and the matrix transforms by congruence `Nᵀ * H * N`. -/
theorem quadraticEval_toEuclideanCLM {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H N : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α H (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N y) =
      quadraticEval α₀ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Nᵀ α) (Nᵀ * H * N) y := by
  rw [quadraticEval_eq_dotProduct, quadraticEval_eq_dotProduct, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 2
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Mixed second-difference identity for a quadratic function with symmetric matrix `H`:
evaluating across the parallelogram `x₀`, `x₀ + u`, `x₀ + v`, `x₀ + u + v` isolates the bilinear
pairing `⟪Matrix.toEuclideanCLM H v, u⟫_ℝ`. -/
theorem quadraticEval_second_diff_of_isSymm {n : ℕ} {α₀ : ℝ} {α : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (x₀ u v : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α H (x₀ + u + v) - quadraticEval α₀ α H (x₀ + u) -
        quadraticEval α₀ α H (x₀ + v) + quadraticEval α₀ α H x₀ =
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v, u⟫_ℝ := by
  have hsym :
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H u, v⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v, u⟫_ℝ :=
    inner_toEuclideanCLM_symm hH u v
  simp only [quadraticEval_apply, map_add, inner_add_left, inner_add_right, hsym]
  ring

/-- Dot-product form of the mixed second-difference identity for `quadraticEval` when `H` is
symmetric. -/
theorem quadraticEval_second_diff_eq_dotProduct_of_isSymm {n : ℕ} {α₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x₀ u v : EuclideanSpace ℝ (Fin n)) :
    quadraticEval α₀ α H (x₀ + u + v) - quadraticEval α₀ α H (x₀ + u) -
        quadraticEval α₀ α H (x₀ + v) + quadraticEval α₀ α H x₀ =
      u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
  rw [quadraticEval_second_diff_of_isSymm hH, real_inner_comm, Matrix.inner_toEuclideanCLM]

/-- Every quadratic function on `ℝⁿ` is `C^∞`-smooth. -/
theorem contDiff_quadraticEval {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadraticEval α₀ α H) := by
  rw [quadraticEval_def]
  exact (contDiff_const.add (contDiff_const.inner (𝕜 := ℝ) contDiff_id)).add
    (contDiff_const.mul
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H).contDiff.inner (𝕜 := ℝ) contDiff_id))

private lemma hasGradientAt_quadraticEval {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadraticEval α₀ α H)
      (α + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((1 / 2 : ℝ) • (H + Hᵀ)) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ α₀ + ⟪α, y⟫_ℝ) (innerSL ℝ α) x := by
    simpa only [Function.comp_def, innerSL_apply_apply] using (innerSL ℝ α).hasFDerivAt.const_add α₀
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪L y, y⟫_ℝ)
      ((innerSL ℝ x).comp L + innerSL ℝ (L x)) x := by
    refine (L.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply, add_apply]
    rw [real_inner_comm (L v) x]
    ring
  rw [quadraticEval_def]
  refine (hlin.add (hquad.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    toDual_apply_apply, smul_eq_mul, map_smul, map_add]
  have hadj : ⟪x, L v⟫_ℝ = ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Hᵀ x, v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left L v x, adjoint_toEuclideanCLM H]
  rw [hadj]
  dsimp [L]
  ring

/-- Gradient of `quadraticEval α₀ α H` at `x` for a general (not necessarily symmetric) matrix `H`:
`∇ (quadraticEval α₀ α H) x = α + Matrix.toEuclideanCLM ((1 / 2) • (H + Hᵀ)) x`. -/
theorem gradient_quadraticEval {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadraticEval α₀ α H) x =
      α + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((1 / 2 : ℝ) • (H + Hᵀ)) x :=
  (hasGradientAt_quadraticEval α₀ α H x).gradient

/-- Gradient of `quadraticEval α₀ α H` at `x` when `H` is symmetric:
`∇ (quadraticEval α₀ α H) x = α + Matrix.toEuclideanCLM H x`. -/
theorem gradient_quadraticEval_of_isSymm {n : ℕ} {α₀ : ℝ} {α : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadraticEval α₀ α H) x = α + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x := by
  rw [gradient_quadraticEval, hH.eq, ← two_smul ℝ H, smul_smul]
  norm_num

/-- Global Hilbert-space Hessian operator of `quadraticEval α₀ α H` for an arbitrary matrix `H`:
it equals the symmetrized operator `Matrix.toEuclideanCLM ((1 / 2) • (H + Hᵀ))`. -/
theorem hessianOperator_quadraticEval {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (quadraticEval α₀ α H) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((1 / 2 : ℝ) • (H + Hᵀ)) := by
  rw [← TauCeti.fderiv_gradient]
  have hfun : gradient (quadraticEval α₀ α H) =
      fun y ↦ α + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((1 / 2 : ℝ) • (H + Hᵀ)) y :=
    funext (gradient_quadraticEval α₀ α H)
  rw [hfun]
  exact ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    ((1 / 2 : ℝ) • (H + Hᵀ))).hasFDerivAt.const_add α).fderiv

/-- Global Hilbert-space Hessian operator of `quadraticEval α₀ α H` when `H` is symmetric:
`TauCeti.hessianOperator (quadraticEval α₀ α H) x = Matrix.toEuclideanCLM H`. -/
theorem hessianOperator_quadraticEval_of_isSymm {n : ℕ} {α₀ : ℝ} {α : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (quadraticEval α₀ α H) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H := by
  rw [hessianOperator_quadraticEval, hH.eq, ← two_smul ℝ H, smul_smul]
  norm_num

/-- Coordinate Hessian matrix of `quadraticEval α₀ α H` on `Set.univ` for an arbitrary matrix `H`:
`TauCeti.hessianMatrixWithin (quadraticEval α₀ α H) Set.univ x = (1 / 2) • (H + Hᵀ)`. -/
theorem hessianMatrixWithin_univ_quadraticEval {n : ℕ} (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrixWithin (quadraticEval α₀ α H) Set.univ x = (1 / 2 : ℝ) • (H + Hᵀ) := by
  have heq :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (TauCeti.hessianMatrixWithin (quadraticEval α₀ α H) Set.univ x) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((1 / 2 : ℝ) • (H + Hᵀ)) := by
    rw [TauCeti.toEuclideanCLM_hessianMatrixWithin_eq, TauCeti.hessianOperatorWithin_univ,
      hessianOperator_quadraticEval]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective heq

/-- Coordinate Hessian matrix of `quadraticEval α₀ α H` on `Set.univ` when `H` is symmetric:
`TauCeti.hessianMatrixWithin (quadraticEval α₀ α H) Set.univ x = H`. -/
theorem hessianMatrixWithin_univ_quadraticEval_of_isSymm {n : ℕ} {α₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrixWithin (quadraticEval α₀ α H) Set.univ x = H := by
  rw [hessianMatrixWithin_univ_quadraticEval, hH.eq, ← two_smul ℝ H, smul_smul]
  norm_num

end QuadraticEval

/-! ### 2. Poisedness for quadratic interpolation -/

section Poisedness

/-- A finite sample set `Y ⊂ ℝⁿ` is poised for quadratic interpolation if
`Y.card = (n + 1) * (n + 2) / 2` and the homogeneous quadratic system
`quadraticEval α₀ α H y = 0` (`y ∈ Y`) with symmetric `H` has only the zero solution. -/
def IsPoisedQuadraticInterp {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  Y.card = (n + 1) * (n + 2) / 2 ∧
    ∀ (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ),
      H.IsSymm → (∀ y ∈ Y, quadraticEval α₀ α H y = 0) → α₀ = 0 ∧ α = 0 ∧ H = 0

/-- Definitional equality for `IsPoisedQuadraticInterp`. -/
theorem isPoisedQuadraticInterp_def {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp Y =
      (Y.card = (n + 1) * (n + 2) / 2 ∧
        ∀ (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ),
          H.IsSymm → (∀ y ∈ Y, quadraticEval α₀ α H y = 0) → α₀ = 0 ∧ α = 0 ∧ H = 0) :=
  rfl

/-- Logical characterization of `IsPoisedQuadraticInterp`. -/
@[grind =]
theorem isPoisedQuadraticInterp_iff {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))} :
    IsPoisedQuadraticInterp Y ↔
      Y.card = (n + 1) * (n + 2) / 2 ∧
        ∀ (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ),
          H.IsSymm → (∀ y ∈ Y, quadraticEval α₀ α H y = 0) → α₀ = 0 ∧ α = 0 ∧ H = 0 :=
  Iff.rfl

/-- A poised sample set in `ℝⁿ` has cardinality `(n + 1) * (n + 2) / 2`. -/
theorem IsPoisedQuadraticInterp.card_eq {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) :
    Y.card = (n + 1) * (n + 2) / 2 :=
  hY.1

/-- Any symmetric quadratic function vanishing on a poised sample set `Y` has zero coefficients. -/
theorem IsPoisedQuadraticInterp.eq_zero_of_forall_mem {n : ℕ}
    {Y : Finset (EuclideanSpace ℝ (Fin n))} (hY : IsPoisedQuadraticInterp Y) {α₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (h0 : ∀ y ∈ Y, quadraticEval α₀ α H y = 0) :
    α₀ = 0 ∧ α = 0 ∧ H = 0 :=
  hY.2 α₀ α H hH h0

/-- Equivalence between `IsPoisedQuadraticInterp Y` and unique solvability of the homogeneous
linear system `∀ y ∈ Y, quadraticEval p.1 p.2.1 p.2.2.1 y = 0` over symmetric quadratic triples. -/
theorem isPoisedQuadraticInterp_iff_existsUnique_zero {n : ℕ}
    (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp Y ↔
      Y.card = (n + 1) * (n + 2) / 2 ∧
        ∃! p : ℝ × EuclideanSpace ℝ (Fin n) × {H : Matrix (Fin n) (Fin n) ℝ // H.IsSymm},
          ∀ y ∈ Y, quadraticEval p.1 p.2.1 p.2.2.1 y = 0 := by
  let p₀ : ℝ × EuclideanSpace ℝ (Fin n) × {H : Matrix (Fin n) (Fin n) ℝ // H.IsSymm} :=
    (0, 0, ⟨0, Matrix.isSymm_zero⟩)
  have hp₀ : ∀ y ∈ Y, quadraticEval p₀.1 p₀.2.1 p₀.2.2.1 y = 0 := fun y _ ↦ by simp [p₀]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨p₀, hp₀, ?_⟩, fun ⟨p, hp, huniq⟩ α₀ α H hH hy ↦ ?_⟩
  · rintro ⟨α₀, α, ⟨H, hH⟩⟩ hy
    obtain ⟨rfl, rfl, rfl⟩ := h α₀ α H hH hy
    rfl
  · have heq : (α₀, α, ⟨H, hH⟩) = p₀ := (huniq (α₀, α, ⟨H, hH⟩) hy).trans (huniq p₀ hp₀).symm
    exact ⟨congrArg Prod.fst heq, congrArg (fun q ↦ q.2.1) heq, congrArg (fun q ↦ q.2.2.1) heq⟩

private lemma isPoisedQuadraticInterp_translate_of_poised {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) :
    IsPoisedQuadraticInterp (Y.image (fun y ↦ c + y)) := by
  classical
  refine ⟨by rw [Finset.card_image_of_injective Y (add_right_injective c), hY.card_eq], ?_⟩
  intro α₀ α H hH hzero
  have hpull : ∀ y ∈ Y,
      quadraticEval (quadraticEval α₀ α H c)
        (α + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H c) H y = 0 := by
    intro y hy
    rw [← quadraticEval_add_of_isSymm hH c y]
    exact hzero (c + y) (Finset.mem_image_of_mem _ hy)
  obtain ⟨hc0, hαc, hH0⟩ := hY.eq_zero_of_forall_mem hH hpull
  subst hH0
  have hα0 : α = 0 := by simpa using hαc
  subst hα0
  exact ⟨by simpa using hc0, rfl, rfl⟩

/-- Left translation `y ↦ c + y` preserves poisedness for quadratic interpolation. -/
theorem isPoisedQuadraticInterp_translate_iff {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp (Y.image (fun y ↦ c + y)) ↔ IsPoisedQuadraticInterp Y := by
  classical
  refine ⟨fun h ↦ ?_, isPoisedQuadraticInterp_translate_of_poised c⟩
  have himg : (Y.image (fun y ↦ c + y)).image (fun z ↦ -c + z) = Y := by
    rw [Finset.image_image]
    have hcomp : ((fun z ↦ -c + z) ∘ fun y ↦ c + y) = id :=
      funext fun y ↦ neg_add_cancel_left c y
    rw [hcomp, Finset.image_id]
  exact himg ▸ isPoisedQuadraticInterp_translate_of_poised (-c) h

/-- Right translation `y ↦ y + c` preserves poisedness for quadratic interpolation. -/
theorem isPoisedQuadraticInterp_translate_right_iff {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp (Y.image (fun y ↦ y + c)) ↔ IsPoisedQuadraticInterp Y := by
  classical
  have heq : (fun y ↦ y + c) = fun y ↦ c + y := funext fun y ↦ add_comm y c
  rw [heq, isPoisedQuadraticInterp_translate_iff]

/-- Right subtraction `y ↦ y - c` preserves poisedness for quadratic interpolation. -/
theorem isPoisedQuadraticInterp_sub_right_iff {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp (Y.image (fun y ↦ y - c)) ↔ IsPoisedQuadraticInterp Y := by
  classical
  have heq : (fun y ↦ y - c) = fun y ↦ y + (-c) := funext fun y ↦ sub_eq_add_neg y c
  rw [heq, isPoisedQuadraticInterp_translate_right_iff]

private lemma isPoisedQuadraticInterp_map_unit_of_poised {n : ℕ}
    (u : (Matrix (Fin n) (Fin n) ℝ)ˣ) {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) :
    IsPoisedQuadraticInterp
      (Y.image (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (u : Matrix (Fin n) (Fin n) ℝ))) := by
  classical
  let N : Matrix (Fin n) (Fin n) ℝ := u
  let Ninv : Matrix (Fin n) (Fin n) ℝ := ↑(u⁻¹)
  have hleft :
      Function.LeftInverse (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Ninv)
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N) := by
    intro y
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Ninv *
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N) y = y
    rw [← map_mul, show Ninv * N = 1 from u.inv_mul, map_one, one_apply_eq_self]
  refine ⟨by rw [Finset.card_image_of_injective Y hleft.injective, hY.card_eq], ?_⟩
  intro α₀ α H hH hzero
  have hsym' : (Nᵀ * H * N).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  have hpull : ∀ y ∈ Y,
      quadraticEval α₀ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Nᵀ α) (Nᵀ * H * N) y = 0 := by
    intro y hy
    rw [← quadraticEval_toEuclideanCLM]
    exact hzero (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N y) (Finset.mem_image_of_mem _ hy)
  obtain ⟨hα₀, hαN, hHN⟩ := hY.eq_zero_of_forall_mem hsym' hpull
  have hmulT : Ninvᵀ * Nᵀ = 1 := by
    rw [← Matrix.transpose_mul, show N * Ninv = 1 from u.mul_inv, Matrix.transpose_one]
  have hα : α = 0 := by
    calc α = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) 1 α := by simp
      _ = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Ninvᵀ * Nᵀ) α := by rw [hmulT]
      _ = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Ninvᵀ
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Nᵀ α) := by
          rw [map_mul]; rfl
      _ = 0 := by rw [hαN, map_zero]
  have hH0 : H = 0 := by
    calc H = (Ninvᵀ * Nᵀ) * H * (N * Ninv) := by simp [hmulT, show N * Ninv = 1 from u.mul_inv]
      _ = Ninvᵀ * (Nᵀ * H * N) * Ninv := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hHN]; simp
  exact ⟨hα₀, hα, hH0⟩

/-- Invertible linear transformations `Matrix.toEuclideanCLM N` (`IsUnit N`) preserve poisedness
for quadratic interpolation. -/
theorem isPoisedQuadraticInterp_map_isUnit_iff {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsUnit N) (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp
      (Y.image (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N)) ↔ IsPoisedQuadraticInterp Y := by
  classical
  obtain ⟨u, rfl⟩ := hN
  refine ⟨fun h ↦ ?_, isPoisedQuadraticInterp_map_unit_of_poised u⟩
  have himg :
      (Y.image (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (u : Matrix (Fin n) (Fin n) ℝ))).image
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ)) = Y := by
    rw [Finset.image_image]
    have hcomp :
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ)) ∘
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (u : Matrix (Fin n) (Fin n) ℝ))) = id := by
      funext y
      change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (u : Matrix (Fin n) (Fin n) ℝ)) y = y
      rw [← map_mul, Units.inv_mul, map_one, one_apply_eq_self]
    rw [hcomp, Finset.image_id]
  exact himg ▸ isPoisedQuadraticInterp_map_unit_of_poised u⁻¹ h

end Poisedness

/-! ### 3. Symmetric matrix submodule and quadratic interpolation function -/

section QuadraticInterpolation

/-- The `ℝ`-submodule of `n × n` symmetric real matrices (`Hᵀ = H`). -/
def symmMatrixSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H : Matrix (Fin n) (Fin n) ℝ | H.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

/-- Carrier set of `symmMatrixSubmodule`. -/
theorem symmMatrixSubmodule_def (n : ℕ) :
    (symmMatrixSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {H : Matrix (Fin n) (Fin n) ℝ | H.IsSymm} :=
  rfl

/-- Membership in `symmMatrixSubmodule` is matrix symmetry `H.IsSymm`. -/
@[simp, grind =]
theorem mem_symmMatrixSubmodule_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} :
    H ∈ symmMatrixSubmodule n ↔ H.IsSymm :=
  Iff.rfl

/-- Linear isomorphism between `symmMatrixSubmodule n` and functions on the upper-triangular
index set `{p : Fin n × Fin n // p.1 ≤ p.2}`. -/
def symmMatrixUpperTriLinearEquiv (n : ℕ) :
    symmMatrixSubmodule n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) where
  toFun H p := H.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩, by
      ext i j
      rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij.le, hij.not_ge]
      · simp
      · simp [hji.le, hji.not_ge]⟩
  left_inv H := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact H.2.apply i j
  right_inv u := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Forward evaluation of `symmMatrixUpperTriLinearEquiv` on an upper-triangular
index pair. -/
@[simp, grind =]
theorem symmMatrixUpperTriLinearEquiv_apply {n : ℕ} (H : symmMatrixSubmodule n)
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) :
    symmMatrixUpperTriLinearEquiv n H p = H.1 p.1.1 p.1.2 :=
  rfl

/-- Inverse evaluation of `symmMatrixUpperTriLinearEquiv` at `(i, j)` with `i ≤ j`. -/
@[simp]
theorem symmMatrixUpperTriLinearEquiv_symm_apply_of_le {n : ℕ}
    (u : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) {i j : Fin n} (hij : i ≤ j) :
    ((symmMatrixUpperTriLinearEquiv n).symm u).1 i j = u ⟨(i, j), hij⟩ := by
  simp [symmMatrixUpperTriLinearEquiv, hij]

/-- There are `n * (n + 1) / 2` upper-triangular index pairs `(i, j) ∈ Fin n × Fin n` satisfying
`i ≤ j`. -/
theorem card_upperTriIdx (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  rw [Fintype.card_subtype]
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ ¬ p.1 ≤ p.2
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hUL : U.card + L.card = n * n := by
    simpa [U, L, Fintype.card_prod, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
        (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
  have hDU : D ⊆ U := fun p hp ↦ by
    simp only [D, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.le
  have hD_card : D.card = n := by
    have hD_eq : D = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [D, eq_comm]
    rw [hD_eq, Finset.card_image_of_injective _ fun i j h ↦ congrArg Prod.fst h,
      Finset.card_univ, Fintype.card_fin]
  have hL_bij : L.card = (U \ D).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [L, U, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hp ⊢
      exact ⟨hp.le, hp.ne⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨i, j⟩ hp
      simp only [U, D, L, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hp ⊢
      exact ⟨(j, i), lt_of_le_of_ne hp.1 hp.2, rfl⟩
  have hUD : (U \ D).card + D.card = U.card := Finset.card_sdiff_add_card_eq_card hDU
  have h2U : 2 * U.card = n * (n + 1) := by
    have hlin : U.card = L.card + n := by omega
    calc 2 * U.card = U.card + L.card + n := by omega
      _ = n * n + n := by rw [hUL]
      _ = n * (n + 1) := by ring
  change U.card = n * (n + 1) / 2
  rw [← h2U, Nat.mul_div_right U.card zero_lt_two]

/-- The submodule of `n × n` real symmetric matrices is finite-dimensional over `ℝ`. -/
instance instModuleFiniteSymmMatrixSubmodule (n : ℕ) : Module.Finite ℝ (symmMatrixSubmodule n) :=
  Module.Finite.equiv (symmMatrixUpperTriLinearEquiv n).symm

/-- The real vector space of `n × n` symmetric matrices has dimension `n * (n + 1) / 2`. -/
theorem finrank_symmMatrixSubmodule (n : ℕ) :
    Module.finrank ℝ (symmMatrixSubmodule n) = n * (n + 1) / 2 := by
  rw [(symmMatrixUpperTriLinearEquiv n).finrank_eq, Module.finrank_pi, card_upperTriIdx]

private lemma quad_dim_identity (n : ℕ) :
    1 + (n + n * (n + 1) / 2) = (n + 1) * (n + 2) / 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have h2 : (n + 1) * (n + 2) = 2 * (k + n + 1) := by
    calc (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      _ = 2 * (k + n + 1) := by omega
  rw [hk, h2]
  omega

/-- The parameter space `ℝ × ℝⁿ × symmMatrixSubmodule n` of symmetric quadratic functions on `ℝⁿ`
has dimension `(n + 1) * (n + 2) / 2`. -/
theorem finrank_quadParamSpace (n : ℕ) :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n) × symmMatrixSubmodule n) =
      (n + 1) * (n + 2) / 2 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
    finrank_symmMatrixSubmodule, quad_dim_identity]

private noncomputable def quadEvalLinearMap {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    (ℝ × EuclideanSpace ℝ (Fin n) × symmMatrixSubmodule n) →ₗ[ℝ] (Y → ℝ) where
  toFun p y := quadraticEval p.1 p.2.1 p.2.2.1 y.1
  map_add' p q := by
    ext y
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Submodule.coe_add, quadraticEval_apply,
      map_add, add_apply, inner_add_left]
    ring
  map_smul' c p := by
    ext y
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, quadraticEval_apply,
      map_smul, smul_apply, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
    ring

private lemma bijective_quadEvalLinearMap {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) :
    Function.Bijective (quadEvalLinearMap Y) := by
  have hinj : Function.Injective (quadEvalLinearMap Y) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨α₀, α, ⟨H, hH⟩⟩ hp
    rw [LinearMap.mem_ker] at hp
    have hy : ∀ y ∈ Y, quadraticEval α₀ α H y = 0 := fun y hy ↦
      congr_fun hp ⟨y, hy⟩
    obtain ⟨rfl, rfl, rfl⟩ := hY.eq_zero_of_forall_mem hH hy
    rfl
  have hfin :
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n) × symmMatrixSubmodule n) =
        Module.finrank ℝ (Y → ℝ) := by
    rw [finrank_quadParamSpace, Module.finrank_pi, Fintype.card_coe, hY.card_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- If `Y ⊂ ℝⁿ` is poised for quadratic interpolation, then for every function `f : ℝⁿ → ℝ`
there exists a unique symmetric quadratic triple `(α₀, α, H)` interpolating `f` on `Y`. -/
theorem existsUnique_quadraticEval_eq {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃! p : ℝ × EuclideanSpace ℝ (Fin n) × {H : Matrix (Fin n) (Fin n) ℝ // H.IsSymm},
      ∀ y ∈ Y, quadraticEval p.1 p.2.1 p.2.2.1 y = f y := by
  obtain ⟨p, hp, huniq⟩ := (bijective_quadEvalLinearMap hY).existsUnique (fun y : Y ↦ f y.1)
  refine ⟨p, fun y hy ↦ congr_fun hp ⟨y, hy⟩, fun q hq ↦ huniq q ?_⟩
  ext ⟨y, hy⟩
  exact hq y hy

/-- A finite set `Y ⊂ ℝⁿ` is poised for quadratic interpolation if and only if every function
`f : ℝⁿ → ℝ` admits a unique symmetric quadratic model interpolating `f` on `Y`. -/
theorem isPoisedQuadraticInterp_iff_forall_existsUnique {n : ℕ}
    (Y : Finset (EuclideanSpace ℝ (Fin n))) :
    IsPoisedQuadraticInterp Y ↔
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ∃! p : ℝ × EuclideanSpace ℝ (Fin n) × {H : Matrix (Fin n) (Fin n) ℝ // H.IsSymm},
          ∀ y ∈ Y, quadraticEval p.1 p.2.1 p.2.2.1 y = f y := by
  refine ⟨existsUnique_quadraticEval_eq, fun hall ↦ ?_⟩
  have hbij : Function.Bijective (quadEvalLinearMap Y) := by
    rw [Function.bijective_iff_existsUnique]
    intro g
    classical
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if hx : x ∈ Y then g ⟨x, hx⟩ else 0
    obtain ⟨p, hp, huniq⟩ := hall f
    refine ⟨p, ?_, fun q hq ↦ huniq q fun y hy ↦ ?_⟩
    · ext ⟨y, hy⟩
      simpa [quadEvalLinearMap, f, hy] using hp y hy
    · simpa [quadEvalLinearMap, f, hy] using congr_fun hq ⟨y, hy⟩
  have hcard : Y.card = (n + 1) * (n + 2) / 2 := by
    have hfin := (LinearEquiv.ofBijective (quadEvalLinearMap Y) hbij).finrank_eq
    rw [finrank_quadParamSpace, Module.finrank_pi, Fintype.card_coe] at hfin
    exact hfin.symm
  rw [isPoisedQuadraticInterp_iff_existsUnique_zero]
  exact ⟨hcard, hall (fun _ ↦ 0)⟩

/-- Constant coefficient `α₀` of the quadratic interpolation function `Q_f(Y)` over `Y` (defaulting
to `0` when `Y` is not poised for quadratic interpolation). -/
noncomputable def quadInterpConst {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := by
  classical
  exact if hY : IsPoisedQuadraticInterp Y then
    (existsUnique_quadraticEval_eq hY f).exists.choose.1
  else 0

/-- Linear coefficient vector `α` of the quadratic interpolation function `Q_f(Y)` over `Y`
(defaulting to `0` when `Y` is not poised for quadratic interpolation). -/
noncomputable def quadInterpLin {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hY : IsPoisedQuadraticInterp Y then
    (existsUnique_quadraticEval_eq hY f).exists.choose.2.1
  else 0

/-- Symmetric Hessian matrix `H` of the quadratic interpolation function `Q_f(Y)` over `Y`
(defaulting to `0` when `Y` is not poised for quadratic interpolation). -/
noncomputable def quadInterpHess {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hY : IsPoisedQuadraticInterp Y then
    (existsUnique_quadraticEval_eq hY f).exists.choose.2.2.1
  else 0

/-- Quadratic interpolation function `Q_f(Y) : ℝⁿ → ℝ` of `f` over `Y`, defined as
`quadraticEval (quadInterpConst Y f) (quadInterpLin Y f) (quadInterpHess Y f)` (defaulting to the
zero function when `Y` is not poised for quadratic interpolation). -/
noncomputable def quadInterpFun {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadraticEval (quadInterpConst Y f) (quadInterpLin Y f) (quadInterpHess Y f) x

/-- Definitional expansion of `quadInterpFun` in terms of `quadraticEval` and its
interpolating coefficients. -/
theorem quadInterpFun_def {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadInterpFun Y f x =
      quadraticEval (quadInterpConst Y f) (quadInterpLin Y f) (quadInterpHess Y f) x :=
  rfl

/-- Totalized fallback: `quadInterpConst Y f = 0` when `Y` is not poised for quadratic
interpolation. -/
theorem quadInterpConst_of_not_isPoisedQuadraticInterp {n : ℕ}
    {Y : Finset (EuclideanSpace ℝ (Fin n))} (hY : ¬ IsPoisedQuadraticInterp Y)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadInterpConst Y f = 0 := by
  unfold quadInterpConst
  split_ifs
  rfl

/-- Totalized fallback: `quadInterpLin Y f = 0` when `Y` is not poised for quadratic
interpolation. -/
theorem quadInterpLin_of_not_isPoisedQuadraticInterp {n : ℕ}
    {Y : Finset (EuclideanSpace ℝ (Fin n))} (hY : ¬ IsPoisedQuadraticInterp Y)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadInterpLin Y f = 0 := by
  unfold quadInterpLin
  split_ifs
  rfl

/-- Totalized fallback: `quadInterpHess Y f = 0` when `Y` is not poised for quadratic
interpolation. -/
theorem quadInterpHess_of_not_isPoisedQuadraticInterp {n : ℕ}
    {Y : Finset (EuclideanSpace ℝ (Fin n))} (hY : ¬ IsPoisedQuadraticInterp Y)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadInterpHess Y f = 0 := by
  unfold quadInterpHess
  split_ifs
  rfl

/-- Totalized fallback: `quadInterpFun Y f x = 0` when `Y` is not poised for quadratic
interpolation. -/
theorem quadInterpFun_of_not_isPoisedQuadraticInterp {n : ℕ}
    {Y : Finset (EuclideanSpace ℝ (Fin n))} (hY : ¬ IsPoisedQuadraticInterp Y)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadInterpFun Y f x = 0 := by
  rw [quadInterpFun_def, quadInterpConst_of_not_isPoisedQuadraticInterp hY,
    quadInterpLin_of_not_isPoisedQuadraticInterp hY,
    quadInterpHess_of_not_isPoisedQuadraticInterp hY, quadraticEval_const]

/-- For any poised set `Y`, the interpolating Hessian matrix `quadInterpHess Y f` is symmetric. -/
theorem isSymm_quadInterpHess {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (quadInterpHess Y f).IsSymm := by
  unfold quadInterpHess
  split_ifs
  exact (existsUnique_quadraticEval_eq hY f).exists.choose.2.2.2

/-- On a poised sample set `Y`, `quadInterpFun Y f` interpolates `f` at every point `y ∈ Y`. -/
@[simp]
theorem quadInterpFun_apply_of_mem {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    quadInterpFun Y f y = f y := by
  rw [quadInterpFun_def]
  unfold quadInterpConst quadInterpLin quadInterpHess
  split_ifs
  exact (existsUnique_quadraticEval_eq hY f).exists.choose_spec y hy

/-- Uniqueness characterization of the quadratic interpolation coefficients on a poised set `Y`:
any symmetric quadratic model agreeing with `f` on `Y` has coefficients equal to
`(quadInterpConst Y f, quadInterpLin Y f, quadInterpHess Y f)`. -/
theorem eq_quadInterp_of_isSymm_of_forall_mem {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) {f : EuclideanSpace ℝ (Fin n) → ℝ} {α₀ : ℝ}
    {α : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (h_eq : ∀ y ∈ Y, quadraticEval α₀ α H y = f y) :
    α₀ = quadInterpConst Y f ∧ α = quadInterpLin Y f ∧ H = quadInterpHess Y f := by
  let p : ℝ × EuclideanSpace ℝ (Fin n) × {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm} :=
    (α₀, α, ⟨H, hH⟩)
  have hp : ∀ y ∈ Y, quadraticEval p.1 p.2.1 p.2.2.1 y = f y := h_eq
  have huniq := (existsUnique_quadraticEval_eq hY f).unique hp
    (existsUnique_quadraticEval_eq hY f).exists.choose_spec
  refine ⟨?_, ?_, ?_⟩
  · unfold quadInterpConst
    split_ifs
    exact congrArg Prod.fst huniq
  · unfold quadInterpLin
    split_ifs
    exact congrArg (fun q ↦ q.2.1) huniq
  · unfold quadInterpHess
    split_ifs
    exact congrArg (fun q ↦ q.2.2.1) huniq

/-- Exactness of quadratic interpolation on quadratic functions: on a poised set `Y`,
interpolating `quadraticEval α₀ α H` with symmetric `H` recovers `(α₀, α, H)`. -/
theorem quadInterp_quadraticEval_of_isSymm {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    quadInterpConst Y (quadraticEval α₀ α H) = α₀ ∧
      quadInterpLin Y (quadraticEval α₀ α H) = α ∧
      quadInterpHess Y (quadraticEval α₀ α H) = H := by
  obtain ⟨h1, h2, h3⟩ := eq_quadInterp_of_isSymm_of_forall_mem hY hH fun _ _ ↦ rfl
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- Locality of quadratic interpolation coefficients: on a poised set `Y`, `quadInterpConst`,
`quadInterpLin`, and `quadInterpHess` depend only on the values of `f` on `Y`. -/
theorem quadInterp_congr_on {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : ∀ y ∈ Y, f y = g y) :
    quadInterpConst Y f = quadInterpConst Y g ∧
      quadInterpLin Y f = quadInterpLin Y g ∧
      quadInterpHess Y f = quadInterpHess Y g :=
  eq_quadInterp_of_isSymm_of_forall_mem hY (isSymm_quadInterpHess hY f) fun y hy ↦ by
    rw [← quadInterpFun_def, quadInterpFun_apply_of_mem hY f hy, hfg y hy]

/-- Locality of the quadratic interpolation function: if `f` and `g` agree on a poised set `Y`,
then `quadInterpFun Y f = quadInterpFun Y g`. -/
theorem quadInterpFun_congr_on {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : ∀ y ∈ Y, f y = g y) :
    quadInterpFun Y f = quadInterpFun Y g := by
  obtain ⟨hc, hl, hh⟩ := quadInterp_congr_on hY hfg
  ext x
  rw [quadInterpFun_def, quadInterpFun_def, hc, hl, hh]

/-- Smoothness of the quadratic interpolation function `quadInterpFun Y f`. -/
theorem contDiff_quadInterpFun {n : ℕ} (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ContDiff ℝ ∞ (quadInterpFun Y f) :=
  contDiff_quadraticEval (quadInterpConst Y f) (quadInterpLin Y f) (quadInterpHess Y f)

/-- Gradient of the quadratic interpolation function `quadInterpFun Y f` on a poised set `Y`. -/
theorem gradient_quadInterpFun {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadInterpFun Y f) x =
      quadInterpLin Y f +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (quadInterpHess Y f) x :=
  gradient_quadraticEval_of_isSymm (isSymm_quadInterpHess hY f) x

/-- Global Hessian operator of `quadInterpFun Y f` on a poised set `Y`. -/
theorem hessianOperator_quadInterpFun {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (quadInterpFun Y f) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (quadInterpHess Y f) :=
  hessianOperator_quadraticEval_of_isSymm (isSymm_quadInterpHess hY f) x

/-- Coordinate Hessian matrix of `quadInterpFun Y f` on `Set.univ` for a poised set `Y`: it equals
`quadInterpHess Y f` at every point `x`. -/
theorem hessianMatrixWithin_univ_quadInterpFun {n : ℕ} {Y : Finset (EuclideanSpace ℝ (Fin n))}
    (hY : IsPoisedQuadraticInterp Y) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrixWithin (quadInterpFun Y f) Set.univ x = quadInterpHess Y f :=
  hessianMatrixWithin_univ_quadraticEval_of_isSymm (isSymm_quadInterpHess hY f) x

end QuadraticInterpolation

/-! ### 4. Concrete 6-point benchmark examples in `ℝ²` -/

section BenchmarkExamples

/-- Six-point sample set in `ℝ²` lying on the unit circle:
`{(1, 0), (0, 1), (-1, 0), (0, -1), (1 / √2, 1 / √2), (-1 / √2, -1 / √2)}`. -/
noncomputable def unitCircleSixSet : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1],
    WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2],
    WithLp.toLp 2 ![-1 / Real.sqrt 2, -1 / Real.sqrt 2]}

private lemma inv_sqrt_two_bounds : 0 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 1 := by
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  exact ⟨by positivity, div_lt_one (by positivity) |>.mpr hsqrt⟩

private lemma toLp_pair_ne_of_fst {a₀ a₁ b₀ b₁ : ℝ} (h : a₀ ≠ b₀) :
    WithLp.toLp 2 ![a₀, a₁] ≠ WithLp.toLp 2 ![b₀, b₁] := fun heq ↦
  h (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq)

private lemma toLp_pair_ne_of_snd {a₀ a₁ b₀ b₁ : ℝ} (h : a₁ ≠ b₁) :
    WithLp.toLp 2 ![a₀, a₁] ≠ WithLp.toLp 2 ![b₀, b₁] := fun heq ↦
  h (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq)

/-- The unit-circle benchmark set `unitCircleSixSet` consists of `6` distinct points in `ℝ²`. -/
theorem card_unitCircleSixSet : unitCircleSixSet.card = 6 := by
  classical
  obtain ⟨hpos, hlt⟩ := inv_sqrt_two_bounds
  have hneg : -1 / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  unfold unitCircleSixSet
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact toLp_pair_ne_of_fst (by linarith)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_snd (by linarith), toLp_pair_ne_of_snd (by linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_fst (by linarith),
      toLp_pair_ne_of_fst (by linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_snd (by linarith),
      toLp_pair_ne_of_snd (by linarith), toLp_pair_ne_of_snd (by linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_fst (by linarith),
      toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_fst (by linarith),
      toLp_pair_ne_of_fst (by linarith)⟩

/-- Although `unitCircleSixSet` contains `(2 + 1) * (2 + 2) / 2 = 6` distinct points in `ℝ²`, it is
not poised for quadratic interpolation because `x ↦ -1 + x₁² + x₂²` vanishes on all `6` points. -/
theorem not_isPoisedQuadraticInterp_unitCircleSixSet :
    ¬ IsPoisedQuadraticInterp unitCircleSixSet := by
  intro hpoised
  let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hH : H.IsSymm := Matrix.isSymm_one.smul 2
  have hval : ∀ x₀ x₁ : ℝ,
      quadraticEval (-1) 0 H (WithLp.toLp 2 ![x₀, x₁]) = -1 + (x₀ ^ 2 + x₁ ^ 2) := by
    intro x₀ x₁
    rw [quadraticEval_eq_dotProduct]
    simp [H, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    ring
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq_neg : (-1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [neg_div, neg_sq, hsq]
  have hzero : ∀ y ∈ unitCircleSixSet, quadraticEval (-1) 0 H y = 0 := by
    classical
    intro y hy
    unfold unitCircleSixSet at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hval] <;> norm_num [hsq, hsq_neg]
  have hα₀ := (hpoised.eq_zero_of_forall_mem hH hzero).1
  norm_num at hα₀

/-- Six-point sample set in `ℝ²` consisting of the origin, four unit coordinate-axis points, and
one diagonal point: `{(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1 / √2, -1 / √2)}`. -/
noncomputable def originCrossDiagSixSet : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1],
    WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2]}

/-- The benchmark set `originCrossDiagSixSet` consists of `6` distinct points in `ℝ²`. -/
theorem card_originCrossDiagSixSet : originCrossDiagSixSet.card = 6 := by
  classical
  obtain ⟨hpos, hlt⟩ := inv_sqrt_two_bounds
  have hneg : -1 / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  unfold originCrossDiagSixSet
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact toLp_pair_ne_of_fst (by linarith)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_fst (by linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_snd (by linarith),
      toLp_pair_ne_of_snd (by linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_fst (by linarith),
      toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_fst (by linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_snd (by linarith),
      toLp_pair_ne_of_fst (by linarith), toLp_pair_ne_of_snd (by linarith),
      toLp_pair_ne_of_fst (by linarith)⟩

/-- The six-point benchmark set `originCrossDiagSixSet` is poised for quadratic interpolation in
`ℝ²`. -/
theorem isPoisedQuadraticInterp_originCrossDiagSixSet :
    IsPoisedQuadraticInterp originCrossDiagSixSet := by
  refine ⟨card_originCrossDiagSixSet, ?_⟩
  intro α₀ α H hH hzero
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ originCrossDiagSixSet → quadraticEval α₀ α H y = 0 := hzero
  have hexpand : ∀ x₀ x₁ : ℝ,
      quadraticEval α₀ α H (WithLp.toLp 2 ![x₀, x₁]) =
        α₀ + α 0 * x₀ + α 1 * x₁ + (1 / 2) * H 0 0 * x₀ ^ 2 + H 0 1 * x₀ * x₁ +
          (1 / 2) * H 1 1 * x₁ ^ 2 := by
    intro x₀ x₁
    have h10 : H 1 0 = H 0 1 := hH.apply 0 1
    rw [quadraticEval_eq_dotProduct]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.mulVec, dotProduct, h10]
    ring
  have hp0 : quadraticEval α₀ α H (WithLp.toLp 2 ![0, 0]) = 0 := by
    apply hmem; classical unfold originCrossDiagSixSet; simp
  have hp1 : quadraticEval α₀ α H (WithLp.toLp 2 ![1, 0]) = 0 := by
    apply hmem; classical unfold originCrossDiagSixSet; simp
  have hp2 : quadraticEval α₀ α H (WithLp.toLp 2 ![0, 1]) = 0 := by
    apply hmem; classical unfold originCrossDiagSixSet; simp
  have hp3 : quadraticEval α₀ α H (WithLp.toLp 2 ![-1, 0]) = 0 := by
    apply hmem; classical unfold originCrossDiagSixSet; simp
  have hp4 : quadraticEval α₀ α H (WithLp.toLp 2 ![0, -1]) = 0 := by
    apply hmem; classical unfold originCrossDiagSixSet; simp
  have hp5 : quadraticEval α₀ α H (WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2]) = 0 := by
    apply hmem; classical unfold originCrossDiagSixSet; simp
  rw [hexpand] at hp0 hp1 hp2 hp3 hp4 hp5
  have hα₀ : α₀ = 0 := by linarith
  have hα0 : α 0 = 0 := by linarith
  have hH00 : H 0 0 = 0 := by linarith
  have hα1 : α 1 = 0 := by linarith
  have hH11 : H 1 1 = 0 := by linarith
  rw [hα₀, hα0, hα1, hH00, hH11] at hp5
  have hmul : (1 / Real.sqrt 2) * (-1 / Real.sqrt 2) = -(1 / 2) := by
    rw [neg_div, mul_neg, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc (H 0 1), hmul] at hp5
  have hH01 : H 0 1 = 0 := by linarith
  have hH10 : H 1 0 = 0 := (hH.apply 0 1).trans hH01
  refine ⟨hα₀, ?_, ?_⟩
  · ext i
    fin_cases i
    · exact hα0
    · exact hα1
  · ext i j
    fin_cases i <;> fin_cases j
    · exact hH00
    · exact hH01
    · exact hH10
    · exact hH11

end BenchmarkExamples

end Papers.arxiv_2304_03222
