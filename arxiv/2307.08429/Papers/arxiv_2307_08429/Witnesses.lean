module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Prudente, D. R. Souza, "Global
   convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems",
   arXiv:2307.08429, https://arxiv.org/abs/2307.08429, DOI:
   https://doi.org/10.1007/s10589-024-00571-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2307_08429.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonconvex and Strictly Convex Multiobjective BFGS Benchmark Trajectories

This module constructs under standard Lean axioms genuine two-variable, two-objective (`n = 2`,
`m = 2`) smooth benchmark optimization problems with conflicting gradients and an explicit infinite
modified BFGS execution trajectory (`IsMBFGSSequence`) that simultaneously inhabits
all global and local superlinear convergence hypotheses of Sections 2, 3, and 4 of L. F. Prudente
and D. R. Souza, *Global convergence of a BFGS-type algorithm for nonconvex multiobjective
optimization problems* (`arXiv:2307.08429v2`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Concrete `n = 2, m = 2` nonconvex and strictly convex benchmark objectives**:
  `nonconvexBenchObj` (`nonconvexBenchObj_def`, `nonconvexBenchObj_zero`, `nonconvexBenchObj_one`),
  `strictConvexBenchObj` (`strictConvexBenchObj_def`, `strictConvexBenchObj_zero`,
  `strictConvexBenchObj_one`), `nonconvexBenchObj_axis_eq`, and `strictConvexBenchObj_axis_eq`.
- **Smoothness, conflicting gradients, nonconvexity vs strict convexity, Pareto optimality,
  Hessians, and sublevel-set regularity**:
  `contDiff_nonconvexBenchObj`, `contDiff_one_nonconvexBenchObj`, `contDiff_strictConvexBenchObj`,
  `contDiff_one_strictConvexBenchObj`, `gradient_nonconvexBenchObj_zero`,
  `gradient_nonconvexBenchObj_one`, `gradient_strictConvexBenchObj_zero`,
  `gradient_strictConvexBenchObj_one`, `gradient_nonconvexBenchObj_zero_ne_one`,
  `gradient_strictConvexBenchObj_zero_ne_one`, `not_convexOn_nonconvexBenchObj_zero`,
  `not_convexOn_nonconvexBenchObj_one`, `strictConvexOn_strictConvexBenchObj`,
  `isEfficient_nonconvexBenchObj_zero`, `isLocallyEfficient_nonconvexBenchObj_zero`,
  `isEfficient_strictConvexBenchObj_zero`, `isLocallyEfficient_strictConvexBenchObj_zero`,
  `hessianMatrix_nonconvexBenchObj`, `hessianMatrix_strictConvexBenchObj`,
  `hessianMatrix_nonconvexBenchObj_zero`, `posDef_hessianMatrix_nonconvexBenchObj_zero`,
  `hessianMatrix_strictConvexBenchObj_zero`, `posDef_hessianMatrix_strictConvexBenchObj_zero`,
  `norm_hessianMatrix_nonconvexBenchObj_sub_zero_le`, `exists_hessian_holder_nonconvexBenchObj`,
  `norm_hessianMatrix_strictConvexBenchObj_sub_zero_le`,
  `exists_hessian_holder_strictConvexBenchObj`, `isBounded_levelSet_nonconvexBenchObj`,
  `exists_open_lipschitz_grad_nonconvexBenchObj`, `isBounded_levelSet_strictConvexBenchObj`, and
  `exists_open_lipschitz_grad_strictConvexBenchObj`.
- **Explicit infinite modified BFGS trajectory, simultaneous multiplier choices, summable
  regularization, and bounded Hessian approximations**:
  `benchState`, `benchCoord`, `benchCurv`, `benchCoord_pos`, `benchCoord_succ_le_half`,
  `benchCoord_le_geom`, `benchCoord_succ_lt`, `one_add_sq_lt_benchCurv`, `benchCurv_le_two`,
  `benchIter`, `benchHessApprox`, `benchStep`, `benchMu`, `benchTheta`,
  `not_isParetoCritical_nonconvexBenchObj_benchIter`,
  `not_isParetoCritical_strictConvexBenchObj_benchIter`,
  `quasiNewtonDir_nonconvexBenchObj_benchIter`, `quasiNewtonDir_strictConvexBenchObj_benchIter`,
  `isQuasiNewtonKKTMultiplier_nonconvexBenchObj_benchMu`,
  `isQuasiNewtonKKTMultiplier_strictConvexBenchObj_benchMu`,
  `neg_sum_benchMu_gradient_nonconvexBenchObj_eq_steepestDescentDirAt`,
  `neg_sum_benchMu_gradient_strictConvexBenchObj_eq_steepestDescentDirAt`,
  `isMultiobjectiveWolfeStep_nonconvexBenchObj_benchIter`,
  `isMultiobjectiveWolfeStep_strictConvexBenchObj_benchIter`,
  `bfgsUpdate_nonconvexBenchObj_benchHessApprox`,
  `bfgsUpdate_strictConvexBenchObj_benchHessApprox`, `isMBFGSSequence_nonconvexBench`,
  `isMBFGSSequence_strictConvexBench`, `tendsto_benchIter_zero`,
  `summable_mbfgsRegParam_nonconvexBench`, `summable_mbfgsRegParam_strictConvexBench`,
  `isBounded_range_benchHessApprox`, and `isBounded_range_inv_benchHessApprox`.

## Source correspondence

Anchored to `BFGS-Global.tex` (`arXiv:2307.08429v2`):

- `\label{sec:pre}`, `\label{dsd}`:
  `nonconvexBenchObj`, `strictConvexBenchObj`, `not_convexOn_nonconvexBenchObj_zero`,
  `not_convexOn_nonconvexBenchObj_one`, `strictConvexOn_strictConvexBenchObj`,
  `isEfficient_nonconvexBenchObj_zero`, `isEfficient_strictConvexBenchObj_zero`,
  `quasiNewtonDir_nonconvexBenchObj_benchIter`, `quasiNewtonDir_strictConvexBenchObj_benchIter`,
  `isQuasiNewtonKKTMultiplier_nonconvexBenchObj_benchMu`,
  `neg_sum_benchMu_gradient_nonconvexBenchObj_eq_steepestDescentDirAt`.
- `\label{sec:algorithm}`, `\label{mBFGS}`:
  `isBounded_levelSet_nonconvexBenchObj`, `exists_open_lipschitz_grad_nonconvexBenchObj`,
  `isBounded_levelSet_strictConvexBenchObj`, `exists_open_lipschitz_grad_strictConvexBenchObj`,
  `benchIter`, `benchHessApprox`, `benchStep`, `benchMu`, `benchTheta`,
  `isMultiobjectiveWolfeStep_nonconvexBenchObj_benchIter`,
  `bfgsUpdate_nonconvexBenchObj_benchHessApprox`,
  `isMBFGSSequence_nonconvexBench`, `isMBFGSSequence_strictConvexBench`.
- `\label{sec:superlinear}`,
  `\label{sec:rjk}`:
  `hessianMatrix_nonconvexBenchObj_zero`, `posDef_hessianMatrix_nonconvexBenchObj_zero`,
  `hessianMatrix_strictConvexBenchObj_zero`, `posDef_hessianMatrix_strictConvexBenchObj_zero`,
  `exists_hessian_holder_nonconvexBenchObj`, `exists_hessian_holder_strictConvexBenchObj`,
  `tendsto_benchIter_zero`, `summable_mbfgsRegParam_nonconvexBench`,
  `summable_mbfgsRegParam_strictConvexBench`, `isBounded_range_benchHessApprox`,
  `isBounded_range_inv_benchHessApprox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Multiobjective Filter Matrix Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Coordinate and matrix calculus helpers on `EuclideanSpace ℝ (Fin 2)` -/

section Helpers

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · omega

private lemma one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

private lemma sq_le_mul_sq_of_abs_le {u v L : ℝ} (h : |u| ≤ L * |v|) :
    u ^ 2 ≤ L ^ 2 * v ^ 2 := by
  have h1 : |u| ^ 2 ≤ (L * |v|) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) h 2
  rwa [sq_abs, mul_pow, sq_abs] at h1

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

@[simp]
private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x.ofLp i := rfl

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring

private lemma norm_sq_fin2_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2_eq]; ring

private lemma abs_ofLp_le_norm (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |u.ofLp i| ≤ ‖u‖ := by
  have hsq : u.ofLp i ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_fin2_eq]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  nlinarith [abs_nonneg (u.ofLp i), norm_nonneg u, sq_abs (u.ofLp i)]

private lemma toLp_eq_smul_single (a b : ℝ) :
    WithLp.toLp 2 ![a, b] =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp

private lemma hasGradientAt_separable {ψ₀ ψ₁ : ℝ → ℝ} {a b : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h₀ : HasDerivAt ψ₀ a (x.ofLp 0))
    (h₁ : HasDerivAt ψ₁ b (x.ofLp 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ₀ (y.ofLp 0) + ψ₁ (y.ofLp 1))
      (WithLp.toLp 2 ![a, b]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf₀ := h₀.comp_hasFDerivAt x (coordCLM 0).hasFDerivAt
  have hf₁ := h₁.comp_hasFDerivAt x (coordCLM 1).hasFDerivAt
  refine (hf₀.add hf₁).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_fin2_eq, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma hessianMatrix_separable {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g₀ g₁ : ℝ → ℝ} {a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hcd : ContDiff ℝ 2 φ)
    (hgrad : ∀ y, gradient φ y = WithLp.toLp 2 ![g₀ (y.ofLp 0), g₁ (y.ofLp 1)])
    (hg₀ : HasDerivAt g₀ a₂ (x.ofLp 0)) (hg₁ : HasDerivAt g₁ b₂ (x.ofLp 1)) :
    Optimization.hessianMatrix φ x = Matrix.diagonal ![a₂, b₂] := by
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hcd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hgrad_eq : gradient φ =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y.ofLp 0) • e₀ + g₁ (y.ofLp 1) • e₁ := by
    ext y i; rw [hgrad y, toLp_eq_smul_single]
  have hf₀ := (hg₀.comp_hasFDerivAt x (coordCLM 0).hasFDerivAt).smul_const e₀
  have hf₁ := (hg₁.comp_hasFDerivAt x (coordCLM 1).hasFDerivAt).smul_const e₁
  have hfd_grad : fderiv ℝ (gradient φ) x =
      (a₂ • coordCLM 0).smulRight e₀ + (b₂ • coordCLM 1).smulRight e₁ := by
    rw [hgrad_eq]; exact (hf₀.add hf₁).fderiv
  ext i k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fderiv i k, hfd_grad]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [e₀, e₁, coordCLM]

private lemma diagonal_mulVec_fin2 (a b : ℝ) (v : Fin 2 → ℝ) :
    Matrix.diagonal ![a, b] *ᵥ v = ![a * v 0, b * v 1] := by
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

private lemma dotProduct_diagonal_mulVec_fin2 (a b : ℝ) (u v : Fin 2 → ℝ) :
    u ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ v) = a * u 0 * v 0 + b * u 1 * v 1 := by
  rw [diagonal_mulVec_fin2, dotProduct, Fin.sum_univ_two]; simp; ring

private lemma posDef_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal ![a, b])) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_diagonal_mulVec_fin2]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall; push Not at hall; apply hv
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hall.1, hall.2]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

private lemma norm_diagonal_fin2_le {a b C : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    ‖Matrix.diagonal ![a, b]‖ ≤ C := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · simpa [Real.norm_eq_abs] using ha
  · simpa [Real.norm_eq_abs] using hb

end Helpers

/-! ### Concrete nonconvex and strictly convex two-objective benchmark functions -/

section BenchmarkFunctions

/-- Smooth nonconvex two-variable, two-objective benchmark map
`F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ` with conflicting linear terms in coordinate `0`,
a nonconvex `2 * sin(x₀) ^ 2` perturbation, and a coercive quartic-quadratic potential in
coordinate `1`. -/
noncomputable def nonconvexBenchObj (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℝ :=
  if j = 0 then
    (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 + 2 * Real.sin (x.ofLp 0) ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4
  else
    (1 / 2 : ℝ) * (x.ofLp 0 + 1) ^ 2 + 2 * Real.sin (x.ofLp 0) ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4

theorem nonconvexBenchObj_def (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    nonconvexBenchObj x j =
      if j = 0 then
        (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 + 2 * Real.sin (x.ofLp 0) ^ 2 +
          (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4
      else
        (1 / 2 : ℝ) * (x.ofLp 0 + 1) ^ 2 + 2 * Real.sin (x.ofLp 0) ^ 2 +
          (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4 := rfl

@[simp, grind =]
theorem nonconvexBenchObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexBenchObj x 0 =
      (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 + 2 * Real.sin (x.ofLp 0) ^ 2 +
        (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4 := rfl

@[simp, grind =]
theorem nonconvexBenchObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexBenchObj x 1 =
      (1 / 2 : ℝ) * (x.ofLp 0 + 1) ^ 2 + 2 * Real.sin (x.ofLp 0) ^ 2 +
        (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4 := by
  simp [nonconvexBenchObj_def]

/-- Smooth strictly convex two-variable, two-objective benchmark map
`F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ` agreeing with `nonconvexBenchObj` to first order
along the vertical axis `{(0, t) | t ∈ ℝ}`. -/
noncomputable def strictConvexBenchObj (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℝ :=
  if j = 0 then
    (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4
  else
    (1 / 2 : ℝ) * (x.ofLp 0 + 1) ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4

theorem strictConvexBenchObj_def (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    strictConvexBenchObj x j =
      if j = 0 then
        (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 +
          (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4
      else
        (1 / 2 : ℝ) * (x.ofLp 0 + 1) ^ 2 +
          (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4 := rfl

@[simp, grind =]
theorem strictConvexBenchObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    strictConvexBenchObj x 0 =
      (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 +
        (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4 := rfl

@[simp, grind =]
theorem strictConvexBenchObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    strictConvexBenchObj x 1 =
      (1 / 2 : ℝ) * (x.ofLp 0 + 1) ^ 2 +
        (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4 := by
  simp [strictConvexBenchObj_def]

/-- Evaluation of `nonconvexBenchObj` along the axis `(0, t)`. -/
theorem nonconvexBenchObj_axis_eq (t : ℝ) (j : Fin 2) :
    nonconvexBenchObj (WithLp.toLp 2 ![0, t]) j =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp

/-- Evaluation of `strictConvexBenchObj` along the axis `(0, t)`. -/
theorem strictConvexBenchObj_axis_eq (t : ℝ) (j : Fin 2) :
    strictConvexBenchObj (WithLp.toLp 2 ![0, t]) j =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp

end BenchmarkFunctions

/-! ### Smoothness, gradients, nonconvexity vs strict convexity, Pareto optimality, and Hessians -/

section BenchmarkProperties

private noncomputable def paramBenchObj (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp 0 + (if j = 0 then -1 else 1)) ^ 2 + κ * Real.sin (x.ofLp 0) ^ 2 +
    ((1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 4)

private lemma nonconvexBenchObj_eq_param : nonconvexBenchObj = paramBenchObj 2 := by
  ext x j; rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp [paramBenchObj] <;> ring

private lemma strictConvexBenchObj_eq_param : strictConvexBenchObj = paramBenchObj 0 := by
  ext x j; rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp [paramBenchObj] <;> ring

private lemma contDiff_paramBenchObj (κ : ℝ) : ContDiff ℝ 2 (paramBenchObj κ) := by
  rw [contDiff_pi]; intro j
  have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) := (coordCLM 0).contDiff
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) := (coordCLM 1).contDiff
  have hsin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x.ofLp 0)) :=
    Real.contDiff_sin.comp h0
  exact ((contDiff_const.mul ((h0.add contDiff_const).pow 2)).add
    (contDiff_const.mul (hsin.pow 2))).add
    ((contDiff_const.mul (h1.pow 2)).add (contDiff_const.mul (h1.pow 4)))

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of `nonconvexBenchObj`. -/
theorem contDiff_nonconvexBenchObj : ContDiff ℝ 2 nonconvexBenchObj := by
  rw [nonconvexBenchObj_eq_param]; exact contDiff_paramBenchObj 2

/-- Continuous differentiability (`ContDiff ℝ 1`) of `nonconvexBenchObj`. -/
theorem contDiff_one_nonconvexBenchObj : ContDiff ℝ 1 nonconvexBenchObj :=
  contDiff_nonconvexBenchObj.of_le (by norm_num)

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of `strictConvexBenchObj`. -/
theorem contDiff_strictConvexBenchObj : ContDiff ℝ 2 strictConvexBenchObj := by
  rw [strictConvexBenchObj_eq_param]; exact contDiff_paramBenchObj 0

/-- Continuous differentiability (`ContDiff ℝ 1`) of `strictConvexBenchObj`. -/
theorem contDiff_one_strictConvexBenchObj : ContDiff ℝ 1 strictConvexBenchObj :=
  contDiff_strictConvexBenchObj.of_le (by norm_num)

private lemma gradient_paramBenchObj (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    gradient (fun y ↦ paramBenchObj κ y j) x =
      WithLp.toLp 2 ![x.ofLp 0 + (if j = 0 then -1 else 1) +
        2 * κ * Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0),
        x.ofLp 1 + x.ofLp 1 ^ 3] := by
  set c : ℝ := if j = 0 then -1 else 1
  have h0 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s + c) ^ 2 + κ * Real.sin s ^ 2)
      (x.ofLp 0 + c + 2 * κ * Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0)) (x.ofLp 0) :=
    (((((hasDerivAt_id' (x.ofLp 0)).add_const c).fun_pow 2).const_mul (1 / 2 : ℝ)).add
      (((Real.hasDerivAt_sin (x.ofLp 0)).fun_pow 2).const_mul κ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s ^ 4)
      (x.ofLp 1 + x.ofLp 1 ^ 3) (x.ofLp 1) :=
    (((hasDerivAt_pow 2 (x.ofLp 1)).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_pow 4 (x.ofLp 1)).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
  exact (hasGradientAt_separable h0 h1).gradient

/-- Exact gradient of objective `0` of `nonconvexBenchObj` at `x`. -/
theorem gradient_nonconvexBenchObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ nonconvexBenchObj y 0) x =
      WithLp.toLp 2 ![x.ofLp 0 - 1 + 4 * Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0),
        x.ofLp 1 + x.ofLp 1 ^ 3] := by
  rw [nonconvexBenchObj_eq_param, gradient_paramBenchObj]
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp only [Matrix.cons_val_zero, ↓reduceIte]; ring
  · simp

/-- Exact gradient of objective `1` of `nonconvexBenchObj` at `x`. -/
theorem gradient_nonconvexBenchObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ nonconvexBenchObj y 1) x =
      WithLp.toLp 2 ![x.ofLp 0 + 1 + 4 * Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0),
        x.ofLp 1 + x.ofLp 1 ^ 3] := by
  rw [nonconvexBenchObj_eq_param, gradient_paramBenchObj]
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp only [Matrix.cons_val_zero, one_ne_zero_fin2, ↓reduceIte]; ring
  · simp

/-- Exact gradient of objective `0` of `strictConvexBenchObj` at `x`. -/
theorem gradient_strictConvexBenchObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ strictConvexBenchObj y 0) x =
      WithLp.toLp 2 ![x.ofLp 0 - 1, x.ofLp 1 + x.ofLp 1 ^ 3] := by
  rw [strictConvexBenchObj_eq_param, gradient_paramBenchObj]
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [sub_eq_add_neg]

/-- Exact gradient of objective `1` of `strictConvexBenchObj` at `x`. -/
theorem gradient_strictConvexBenchObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ strictConvexBenchObj y 1) x =
      WithLp.toLp 2 ![x.ofLp 0 + 1, x.ofLp 1 + x.ofLp 1 ^ 3] := by
  rw [strictConvexBenchObj_eq_param, gradient_paramBenchObj]
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp

/-- Conflicting objective gradients of `nonconvexBenchObj` at the origin `0`
(`(-1, 0) ≠ (1, 0)`). -/
theorem gradient_nonconvexBenchObj_zero_ne_one :
    gradient (fun y ↦ nonconvexBenchObj y 0) 0 ≠
      gradient (fun y ↦ nonconvexBenchObj y 1) 0 := by
  rw [gradient_nonconvexBenchObj_zero, gradient_nonconvexBenchObj_one]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  simp only [WithLp.ofLp_zero, Pi.zero_apply, Real.sin_zero, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- Conflicting objective gradients of `strictConvexBenchObj` at the origin `0`
(`(-1, 0) ≠ (1, 0)`). -/
theorem gradient_strictConvexBenchObj_zero_ne_one :
    gradient (fun y ↦ strictConvexBenchObj y 0) 0 ≠
      gradient (fun y ↦ strictConvexBenchObj y 1) 0 := by
  rw [gradient_strictConvexBenchObj_zero, gradient_strictConvexBenchObj_one]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- Genuine nonconvexity of objective `0` of `nonconvexBenchObj` on `Set.univ`, witnessed by the
midpoint `(π / 2, 0)` of `(0, 0)` and `(π, 0)`. -/
theorem not_convexOn_nonconvexBenchObj_zero :
    ¬ ConvexOn ℝ Set.univ (fun y ↦ nonconvexBenchObj y 0) := by
  intro hconv
  let u : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
  have hmid := hconv.2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = WithLp.toLp 2 ![Real.pi / 2, 0] := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [u, v, div_eq_inv_mul]
  rw [hpt] at hmid
  simp only [u, v, nonconvexBenchObj_zero, WithLp.ofLp_zero, Pi.zero_apply, Real.sin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi, Real.sin_pi_div_two,
    smul_eq_mul] at hmid
  nlinarith [Real.pi_pos, Real.pi_lt_four]

/-- Genuine nonconvexity of objective `1` of `nonconvexBenchObj` on `Set.univ`, witnessed by the
midpoint `(π / 2, 0)` of `(0, 0)` and `(π, 0)`. -/
theorem not_convexOn_nonconvexBenchObj_one :
    ¬ ConvexOn ℝ Set.univ (fun y ↦ nonconvexBenchObj y 1) := by
  intro hconv
  let u : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
  have hmid := hconv.2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = WithLp.toLp 2 ![Real.pi / 2, 0] := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [u, v, div_eq_inv_mul]
  rw [hpt] at hmid
  simp only [u, v, nonconvexBenchObj_one, WithLp.ofLp_zero, Pi.zero_apply, Real.sin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi, Real.sin_pi_div_two,
    smul_eq_mul] at hmid
  nlinarith [Real.pi_pos, Real.pi_lt_four]

private lemma quartic_convex_diff_nonneg {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    0 ≤ a * x ^ 4 + b * y ^ 4 - (a * x + b * y) ^ 4 := by
  have hb_eq : b = 1 - a := by linarith
  have hid : a * x ^ 4 + b * y ^ 4 - (a * x + b * y) ^ 4 =
      (1 / 6 : ℝ) * a * b * (x - y) ^ 2 *
        ((6 * y + 2 * (1 + a) * (x - y)) ^ 2 + ((1 - a) ^ 2 + 1 + a ^ 2) * (x - y) ^ 2) := by
    rw [hb_eq]; ring
  rw [hid]; positivity

/-- Componentwise strict convexity of `strictConvexBenchObj` on `Set.univ`. -/
theorem strictConvexOn_strictConvexBenchObj :
    ∀ j, StrictConvexOn ℝ Set.univ (fun y ↦ strictConvexBenchObj y j) := by
  intro j
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hne : u.ofLp 0 ≠ v.ofLp 0 ∨ u.ofLp 1 ≠ v.ofLp 1 := by
    by_contra hall; push Not at hall; apply huv
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hall.1, hall.2]
  have hpos_sq : 0 < (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
    · nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_pos_of_ne_zero (sub_ne_zero.mpr h1)]
  have hquart := quartic_convex_diff_nonneg (x := u.ofLp 1) (y := v.ofLp 1) ha hb hab
  have hb_eq : b = 1 - a := by linarith
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [strictConvexBenchObj_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hquad : a * ((1 / 2 : ℝ) * (u.ofLp 0 - 1) ^ 2 + (1 / 2 : ℝ) * u.ofLp 1 ^ 2) +
        b * ((1 / 2 : ℝ) * (v.ofLp 0 - 1) ^ 2 + (1 / 2 : ℝ) * v.ofLp 1 ^ 2) -
        ((1 / 2 : ℝ) * (a * u.ofLp 0 + b * v.ofLp 0 - 1) ^ 2 +
          (1 / 2 : ℝ) * (a * u.ofLp 1 + b * v.ofLp 1) ^ 2) =
        (1 / 2 : ℝ) * a * b * ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2) := by
      rw [hb_eq]; ring
    nlinarith [mul_pos (mul_pos ha hb) hpos_sq]
  · simp only [strictConvexBenchObj_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hquad : a * ((1 / 2 : ℝ) * (u.ofLp 0 + 1) ^ 2 + (1 / 2 : ℝ) * u.ofLp 1 ^ 2) +
        b * ((1 / 2 : ℝ) * (v.ofLp 0 + 1) ^ 2 + (1 / 2 : ℝ) * v.ofLp 1 ^ 2) -
        ((1 / 2 : ℝ) * (a * u.ofLp 0 + b * v.ofLp 0 + 1) ^ 2 +
          (1 / 2 : ℝ) * (a * u.ofLp 1 + b * v.ofLp 1) ^ 2) =
        (1 / 2 : ℝ) * a * b * ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2) := by
      rw [hb_eq]; ring
    nlinarith [mul_pos (mul_pos ha hb) hpos_sq]

private lemma isEfficient_paramBenchObj_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    IsEfficient Set.univ (paramBenchObj κ) 0 := by
  refine isEfficient_iff_eq_of_le.mpr ⟨Set.mem_univ 0, fun x _ hle ↦ ?_⟩
  have h0 : paramBenchObj κ x 0 ≤ paramBenchObj κ 0 0 := hle 0
  have h1 : paramBenchObj κ x 1 ≤ paramBenchObj κ 0 1 := hle 1
  simp only [paramBenchObj, one_ne_zero_fin2, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply,
    Real.sin_zero] at h0 h1
  have hsin_nn : 0 ≤ κ * Real.sin (x.ofLp 0) ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have hx0 : x.ofLp 0 = 0 := by
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 1 ^ 2)]
  have hx1 : x.ofLp 1 = 0 := by
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 1 ^ 2)]
  have hx : x = 0 := by ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hx0, hx1]
  rw [hx]

/-- Global Pareto efficiency of `0` for `nonconvexBenchObj` on `Set.univ`. -/
theorem isEfficient_nonconvexBenchObj_zero : IsEfficient Set.univ nonconvexBenchObj 0 := by
  rw [nonconvexBenchObj_eq_param]; exact isEfficient_paramBenchObj_zero (by norm_num)

/-- Local Pareto efficiency of `0` for `nonconvexBenchObj` on `Set.univ`. -/
theorem isLocallyEfficient_nonconvexBenchObj_zero :
    IsLocallyEfficient Set.univ nonconvexBenchObj 0 :=
  isEfficient_nonconvexBenchObj_zero.isLocallyEfficient

/-- Global Pareto efficiency of `0` for `strictConvexBenchObj` on `Set.univ`. -/
theorem isEfficient_strictConvexBenchObj_zero : IsEfficient Set.univ strictConvexBenchObj 0 := by
  rw [strictConvexBenchObj_eq_param]; exact isEfficient_paramBenchObj_zero le_rfl

/-- Local Pareto efficiency of `0` for `strictConvexBenchObj` on `Set.univ`. -/
theorem isLocallyEfficient_strictConvexBenchObj_zero :
    IsLocallyEfficient Set.univ strictConvexBenchObj 0 :=
  isEfficient_strictConvexBenchObj_zero.isLocallyEfficient

private lemma hessianMatrix_paramBenchObj (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    Optimization.hessianMatrix (fun y ↦ paramBenchObj κ y j) x =
      Matrix.diagonal ![1 + 2 * κ * (Real.cos (x.ofLp 0) ^ 2 - Real.sin (x.ofLp 0) ^ 2),
        1 + 3 * x.ofLp 1 ^ 2] := by
  have hcd : ContDiff ℝ 2 (fun y ↦ paramBenchObj κ y j) :=
    (contDiff_pi.mp (contDiff_paramBenchObj κ)) j
  set c : ℝ := if j = 0 then -1 else 1
  have hg0 : HasDerivAt (fun s : ℝ ↦ s + c + 2 * κ * Real.sin s * Real.cos s)
      (1 + 2 * κ * (Real.cos (x.ofLp 0) ^ 2 - Real.sin (x.ofLp 0) ^ 2)) (x.ofLp 0) :=
    (((hasDerivAt_id' (x.ofLp 0)).add_const c).add
      (((Real.hasDerivAt_sin (x.ofLp 0)).const_mul (2 * κ)).fun_mul
        (Real.hasDerivAt_cos (x.ofLp 0)))).congr_deriv (by ring)
  have hg1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 3) (1 + 3 * x.ofLp 1 ^ 2) (x.ofLp 1) :=
    ((hasDerivAt_id' (x.ofLp 1)).add (hasDerivAt_pow 3 (x.ofLp 1))).congr_deriv (by ring)
  exact hessianMatrix_separable hcd (fun y ↦ gradient_paramBenchObj κ y j) hg0 hg1

/-- Exact coordinate Hessian matrix of `nonconvexBenchObj` at any `x` and objective `j`. -/
theorem hessianMatrix_nonconvexBenchObj (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    Optimization.hessianMatrix (fun y ↦ nonconvexBenchObj y j) x =
      Matrix.diagonal ![1 + 4 * (Real.cos (x.ofLp 0) ^ 2 - Real.sin (x.ofLp 0) ^ 2),
        1 + 3 * x.ofLp 1 ^ 2] := by
  rw [nonconvexBenchObj_eq_param, hessianMatrix_paramBenchObj]
  congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp only [Matrix.cons_val_zero]; ring
  · simp

/-- Exact coordinate Hessian matrix of `strictConvexBenchObj` at any `x` and objective `j`. -/
theorem hessianMatrix_strictConvexBenchObj (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    Optimization.hessianMatrix (fun y ↦ strictConvexBenchObj y j) x =
      Matrix.diagonal ![1, 1 + 3 * x.ofLp 1 ^ 2] := by
  rw [strictConvexBenchObj_eq_param, hessianMatrix_paramBenchObj]
  congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp

/-- At the Pareto optimal point `0`, every objective of `nonconvexBenchObj` has diagonal Hessian
matrix `Matrix.diagonal ![5, 1]`. -/
theorem hessianMatrix_nonconvexBenchObj_zero (j : Fin 2) :
    Optimization.hessianMatrix (fun y ↦ nonconvexBenchObj y j) 0 = Matrix.diagonal ![5, 1] := by
  rw [hessianMatrix_nonconvexBenchObj]
  congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp; norm_num
  · simp

/-- Positive definiteness of the Hessian matrix of every objective of `nonconvexBenchObj` at `0`. -/
theorem posDef_hessianMatrix_nonconvexBenchObj_zero (j : Fin 2) :
    (Optimization.hessianMatrix (fun y ↦ nonconvexBenchObj y j) 0).PosDef := by
  rw [hessianMatrix_nonconvexBenchObj_zero]
  exact posDef_diagonal_fin2 (by norm_num) (by norm_num)

/-- At the Pareto optimal point `0`, every objective of `strictConvexBenchObj` has Hessian matrix
`Matrix.diagonal ![1, 1]`. -/
theorem hessianMatrix_strictConvexBenchObj_zero (j : Fin 2) :
    Optimization.hessianMatrix (fun y ↦ strictConvexBenchObj y j) 0 =
      Matrix.diagonal ![1, 1] := by
  rw [hessianMatrix_strictConvexBenchObj]
  congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp

/-- Positive definiteness of the Hessian matrix of every objective of `strictConvexBenchObj` at
`0`. -/
theorem posDef_hessianMatrix_strictConvexBenchObj_zero (j : Fin 2) :
    (Optimization.hessianMatrix (fun y ↦ strictConvexBenchObj y j) 0).PosDef := by
  rw [hessianMatrix_strictConvexBenchObj_zero]
  exact posDef_diagonal_fin2 (by norm_num) (by norm_num)

/-- Local Lipschitz (`ν = 1`) operator-norm bound for the Hessian matrices of `nonconvexBenchObj`
on `Metric.ball 0 1` around `0`. -/
theorem norm_hessianMatrix_nonconvexBenchObj_sub_zero_le
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (j : Fin 2) :
    ‖Optimization.hessianMatrix (fun z ↦ nonconvexBenchObj z j) y -
      Optimization.hessianMatrix (fun z ↦ nonconvexBenchObj z j) 0‖ ≤
      8 * ‖y - 0‖ ^ (1 : ℝ) := by
  rw [Metric.mem_ball, dist_zero_right] at hy
  rw [hessianMatrix_nonconvexBenchObj, hessianMatrix_nonconvexBenchObj_zero, Real.rpow_one,
    sub_zero]
  have hdiag : Matrix.diagonal ![1 + 4 * (Real.cos (y.ofLp 0) ^ 2 - Real.sin (y.ofLp 0) ^ 2),
      1 + 3 * y.ofLp 1 ^ 2] - Matrix.diagonal ![5, 1] =
      Matrix.diagonal ![-8 * Real.sin (y.ofLp 0) ^ 2, 3 * y.ofLp 1 ^ 2] := by
    have htrig : 1 + 4 * (Real.cos (y.ofLp 0) ^ 2 - Real.sin (y.ofLp 0) ^ 2) - 5 =
        -8 * Real.sin (y.ofLp 0) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (y.ofLp 0)]
    ext i k; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [htrig]
  rw [hdiag]
  refine norm_diagonal_fin2_le (by positivity) ?_ ?_
  · have hsin_sq : Real.sin (y.ofLp 0) ^ 2 ≤ ‖y‖ := by
      have h0 : (y.ofLp 0) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_fin2_eq]; nlinarith [sq_nonneg (y.ofLp 1)]
      have h1 : Real.sin (y.ofLp 0) ^ 2 ≤ ‖y‖ ^ 2 := Real.sin_sq_le_sq.trans h0
      nlinarith [norm_nonneg y, hy.le]
    have habs : |-8 * Real.sin (y.ofLp 0) ^ 2| = 8 * Real.sin (y.ofLp 0) ^ 2 := by
      rw [abs_mul, show |(-8 : ℝ)| = 8 by norm_num, abs_of_nonneg (sq_nonneg _)]
    linarith
  · have hy1_sq : y.ofLp 1 ^ 2 ≤ ‖y‖ := by
      have h1 : y.ofLp 1 ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_fin2_eq]; nlinarith [sq_nonneg (y.ofLp 0)]
      nlinarith [norm_nonneg y, hy.le]
    have habs : |3 * y.ofLp 1 ^ 2| = 3 * y.ofLp 1 ^ 2 := abs_of_nonneg (by positivity)
    linarith [norm_nonneg y]

/-- Hölder continuity (`ν = 1 ∈ Set.Ioc 0 1`, `M = 8 > 0`) of the Hessian matrices of
`nonconvexBenchObj` on `Metric.ball 0 1`. -/
theorem exists_hessian_holder_nonconvexBenchObj :
    ∃ ν ∈ Set.Ioc (0 : ℝ) 1, ∃ M > 0,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ j,
        ‖Optimization.hessianMatrix (fun z ↦ nonconvexBenchObj z j) y -
          Optimization.hessianMatrix (fun z ↦ nonconvexBenchObj z j) 0‖ ≤
          M * ‖y - 0‖ ^ ν :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, 8, by norm_num, fun _ hy j ↦
    norm_hessianMatrix_nonconvexBenchObj_sub_zero_le hy j⟩

/-- Local Lipschitz (`ν = 1`) operator-norm bound for the Hessian matrices of
`strictConvexBenchObj` on `Metric.ball 0 1` around `0`. -/
theorem norm_hessianMatrix_strictConvexBenchObj_sub_zero_le
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (j : Fin 2) :
    ‖Optimization.hessianMatrix (fun z ↦ strictConvexBenchObj z j) y -
      Optimization.hessianMatrix (fun z ↦ strictConvexBenchObj z j) 0‖ ≤
      3 * ‖y - 0‖ ^ (1 : ℝ) := by
  rw [Metric.mem_ball, dist_zero_right] at hy
  rw [hessianMatrix_strictConvexBenchObj, hessianMatrix_strictConvexBenchObj_zero, Real.rpow_one,
    sub_zero]
  have hdiag : Matrix.diagonal ![1, 1 + 3 * y.ofLp 1 ^ 2] - Matrix.diagonal ![1, 1] =
      Matrix.diagonal ![0, 3 * y.ofLp 1 ^ 2] := by
    ext i k; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp
  rw [hdiag]
  refine norm_diagonal_fin2_le (by positivity) (by rw [abs_zero]; positivity) ?_
  have hy1_sq : y.ofLp 1 ^ 2 ≤ ‖y‖ := by
    have h1 : y.ofLp 1 ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [norm_sq_fin2_eq]; nlinarith [sq_nonneg (y.ofLp 0)]
    nlinarith [norm_nonneg y, hy.le]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * y.ofLp 1 ^ 2)]
  linarith

/-- Hölder continuity (`ν = 1 ∈ Set.Ioc 0 1`, `M = 3 > 0`) of the Hessian matrices of
`strictConvexBenchObj` on `Metric.ball 0 1`. -/
theorem exists_hessian_holder_strictConvexBenchObj :
    ∃ ν ∈ Set.Ioc (0 : ℝ) 1, ∃ M > 0,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ j,
        ‖Optimization.hessianMatrix (fun z ↦ strictConvexBenchObj z j) y -
          Optimization.hessianMatrix (fun z ↦ strictConvexBenchObj z j) 0‖ ≤
          M * ‖y - 0‖ ^ ν :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, 3, by norm_num, fun _ hy j ↦
    norm_hessianMatrix_strictConvexBenchObj_sub_zero_le hy j⟩

private lemma levelSet_paramBenchObj_subset_ball {κ : ℝ} (hκ : 0 ≤ κ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    levelSet (paramBenchObj κ) x₀ ⊆
      Metric.ball 0 (paramBenchObj κ x₀ 0 + paramBenchObj κ x₀ 1 + 1) ∧
    0 < paramBenchObj κ x₀ 0 + paramBenchObj κ x₀ 1 + 1 := by
  have hlow : ∀ z : EuclideanSpace ℝ (Fin 2),
      1 + ‖z‖ ^ 2 ≤ paramBenchObj κ z 0 + paramBenchObj κ z 1 := fun z ↦ by
    rw [norm_sq_fin2_eq]
    simp only [paramBenchObj, one_ne_zero_fin2, ↓reduceIte]
    have hsin : 0 ≤ κ * Real.sin (z.ofLp 0) ^ 2 := mul_nonneg hκ (sq_nonneg _)
    nlinarith [sq_nonneg (z.ofLp 1 ^ 2)]
  have hR_pos : 0 < paramBenchObj κ x₀ 0 + paramBenchObj κ x₀ 1 + 1 := by
    linarith [hlow x₀, sq_nonneg ‖x₀‖]
  refine ⟨fun x hx ↦ ?_, hR_pos⟩
  rw [mem_levelSet_iff] at hx
  have hle : paramBenchObj κ x 0 + paramBenchObj κ x 1 ≤
      paramBenchObj κ x₀ 0 + paramBenchObj κ x₀ 1 := add_le_add (hx 0) (hx 1)
  set C := paramBenchObj κ x₀ 0 + paramBenchObj κ x₀ 1
  have hC1 : 1 ≤ C := by linarith [hlow x₀, sq_nonneg ‖x₀‖]
  have hsq : ‖x‖ ^ 2 < (C + 1) ^ 2 := by nlinarith [hlow x]
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg x]

/-- Boundedness of the sublevel set `levelSet nonconvexBenchObj x₀` for every initial point `x₀`. -/
theorem isBounded_levelSet_nonconvexBenchObj (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded (levelSet nonconvexBenchObj x₀) := by
  rw [nonconvexBenchObj_eq_param]
  exact Metric.isBounded_ball.subset (levelSet_paramBenchObj_subset_ball (by norm_num) x₀).1

/-- Boundedness of the sublevel set `levelSet strictConvexBenchObj x₀` for every initial point
`x₀`. -/
theorem isBounded_levelSet_strictConvexBenchObj (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded (levelSet strictConvexBenchObj x₀) := by
  rw [strictConvexBenchObj_eq_param]
  exact Metric.isBounded_ball.subset (levelSet_paramBenchObj_subset_ball le_rfl x₀).1

private lemma exists_open_lipschitz_grad_paramBenchObj {κ : ℝ} (hκ : 0 ≤ κ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 2)), IsOpen N ∧ levelSet (paramBenchObj κ) x₀ ⊆ N ∧
      ∃ L ≥ (0 : ℝ), ∀ x ∈ N, ∀ y ∈ N, ∀ j,
        ‖gradient (fun z ↦ paramBenchObj κ z j) x -
          gradient (fun z ↦ paramBenchObj κ z j) y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨hsub, hR_pos⟩ := levelSet_paramBenchObj_subset_ball hκ x₀
  set R : ℝ := paramBenchObj κ x₀ 0 + paramBenchObj κ x₀ 1 + 1
  set L : ℝ := 1 + 2 * κ + 3 * R ^ 2
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨Metric.ball 0 R, Metric.isOpen_ball, hsub, L, hL_nn, fun x hx y hy j ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  have hx1 : x.ofLp 1 ^ 2 ≤ R ^ 2 := by
    have h := abs_ofLp_le_norm x 1; nlinarith [abs_nonneg (x.ofLp 1), sq_abs (x.ofLp 1), hx.le]
  have hy1 : y.ofLp 1 ^ 2 ≤ R ^ 2 := by
    have h := abs_ofLp_le_norm y 1; nlinarith [abs_nonneg (y.ofLp 1), sq_abs (y.ofLp 1), hy.le]
  have hxy1 : |x.ofLp 1 * y.ofLp 1| ≤ R ^ 2 := by
    rw [abs_mul]
    nlinarith [(abs_ofLp_le_norm x 1).trans hx.le, (abs_ofLp_le_norm y 1).trans hy.le,
      abs_nonneg (x.ofLp 1), abs_nonneg (y.ofLp 1)]
  have hc0 : |(x.ofLp 0 + (if j = 0 then -1 else 1) +
        2 * κ * Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0)) -
      (y.ofLp 0 + (if j = 0 then -1 else 1) +
        2 * κ * Real.sin (y.ofLp 0) * Real.cos (y.ofLp 0))| ≤ L * |x.ofLp 0 - y.ofLp 0| := by
    have hid : (x.ofLp 0 + (if j = 0 then -1 else 1) +
          2 * κ * Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0)) -
        (y.ofLp 0 + (if j = 0 then -1 else 1) +
          2 * κ * Real.sin (y.ofLp 0) * Real.cos (y.ofLp 0)) =
        (x.ofLp 0 - y.ofLp 0) +
          2 * κ * (Real.sin (x.ofLp 0 - y.ofLp 0) * Real.cos (x.ofLp 0 + y.ofLp 0)) := by
      have hsc : Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0) -
          Real.sin (y.ofLp 0) * Real.cos (y.ofLp 0) =
          Real.sin (x.ofLp 0 - y.ofLp 0) * Real.cos (x.ofLp 0 + y.ofLp 0) := by
        calc Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0) -
              Real.sin (y.ofLp 0) * Real.cos (y.ofLp 0)
            = Real.sin (x.ofLp 0) * Real.cos (x.ofLp 0) *
                (Real.cos (y.ofLp 0) ^ 2 + Real.sin (y.ofLp 0) ^ 2) -
              Real.sin (y.ofLp 0) * Real.cos (y.ofLp 0) *
                (Real.cos (x.ofLp 0) ^ 2 + Real.sin (x.ofLp 0) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
          _ = Real.sin (x.ofLp 0 - y.ofLp 0) * Real.cos (x.ofLp 0 + y.ofLp 0) := by
              rw [Real.sin_sub, Real.cos_add]; ring
      linear_combination 2 * κ * hsc
    rw [hid]
    have htri := abs_add_le (x.ofLp 0 - y.ofLp 0)
      (2 * κ * (Real.sin (x.ofLp 0 - y.ofLp 0) * Real.cos (x.ofLp 0 + y.ofLp 0)))
    have hprod : |2 * κ * (Real.sin (x.ofLp 0 - y.ofLp 0) * Real.cos (x.ofLp 0 + y.ofLp 0))| ≤
        2 * κ * |x.ofLp 0 - y.ofLp 0| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * κ), abs_mul]
      have hsin : |Real.sin (x.ofLp 0 - y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| := Real.abs_sin_le_abs
      have hcos := Real.abs_cos_le_one (x.ofLp 0 + y.ofLp 0)
      have h1 : |Real.sin (x.ofLp 0 - y.ofLp 0)| * |Real.cos (x.ofLp 0 + y.ofLp 0)| ≤
          |x.ofLp 0 - y.ofLp 0| := by
        nlinarith [abs_nonneg (Real.sin (x.ofLp 0 - y.ofLp 0)),
          abs_nonneg (Real.cos (x.ofLp 0 + y.ofLp 0))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hL_ge : 1 + 2 * κ ≤ L := by dsimp [L]; nlinarith [sq_nonneg R]
    nlinarith [abs_nonneg (x.ofLp 0 - y.ofLp 0)]
  have hc1 : |(x.ofLp 1 + x.ofLp 1 ^ 3) - (y.ofLp 1 + y.ofLp 1 ^ 3)| ≤
      L * |x.ofLp 1 - y.ofLp 1| := by
    have hfac : (x.ofLp 1 + x.ofLp 1 ^ 3) - (y.ofLp 1 + y.ofLp 1 ^ 3) =
        (1 + x.ofLp 1 ^ 2 + x.ofLp 1 * y.ofLp 1 + y.ofLp 1 ^ 2) * (x.ofLp 1 - y.ofLp 1) := by ring
    have hnn : 0 ≤ 1 + x.ofLp 1 ^ 2 + x.ofLp 1 * y.ofLp 1 + y.ofLp 1 ^ 2 := by
      nlinarith [sq_nonneg (x.ofLp 1 + y.ofLp 1), sq_nonneg (x.ofLp 1), sq_nonneg (y.ofLp 1)]
    have hleL : 1 + x.ofLp 1 ^ 2 + x.ofLp 1 * y.ofLp 1 + y.ofLp 1 ^ 2 ≤ L := by
      dsimp [L]; linarith [(abs_le.mp hxy1).2]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hleL (abs_nonneg _)
  have hsq : ‖gradient (fun z ↦ paramBenchObj κ z j) x -
      gradient (fun z ↦ paramBenchObj κ z j) y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [mul_pow, norm_sq_fin2_eq, norm_sq_fin2_eq, gradient_paramBenchObj, gradient_paramBenchObj]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [sq_le_mul_sq_of_abs_le hc0, sq_le_mul_sq_of_abs_le hc1]
  nlinarith [norm_nonneg (gradient (fun z ↦ paramBenchObj κ z j) x -
    gradient (fun z ↦ paramBenchObj κ z j) y), mul_nonneg hL_nn (norm_nonneg (x - y))]

/-- Existence of an open neighborhood `N` containing `levelSet nonconvexBenchObj x₀` on which every
objective gradient of `nonconvexBenchObj` is `L`-Lipschitz continuous (`L ≥ 0`). -/
theorem exists_open_lipschitz_grad_nonconvexBenchObj (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 2)), IsOpen N ∧ levelSet nonconvexBenchObj x₀ ⊆ N ∧
      ∃ L ≥ (0 : ℝ), ∀ x ∈ N, ∀ y ∈ N, ∀ j,
        ‖gradient (fun z ↦ nonconvexBenchObj z j) x -
          gradient (fun z ↦ nonconvexBenchObj z j) y‖ ≤ L * ‖x - y‖ := by
  rw [nonconvexBenchObj_eq_param]
  exact exists_open_lipschitz_grad_paramBenchObj (by norm_num) x₀

/-- Existence of an open neighborhood `N` containing `levelSet strictConvexBenchObj x₀` on which
every objective gradient of `strictConvexBenchObj` is `L`-Lipschitz continuous (`L ≥ 0`). -/
theorem exists_open_lipschitz_grad_strictConvexBenchObj (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 2)), IsOpen N ∧ levelSet strictConvexBenchObj x₀ ⊆ N ∧
      ∃ L ≥ (0 : ℝ), ∀ x ∈ N, ∀ y ∈ N, ∀ j,
        ‖gradient (fun z ↦ strictConvexBenchObj z j) x -
          gradient (fun z ↦ strictConvexBenchObj z j) y‖ ≤ L * ‖x - y‖ := by
  rw [strictConvexBenchObj_eq_param]
  exact exists_open_lipschitz_grad_paramBenchObj le_rfl x₀

end BenchmarkProperties

/-! ### Explicit infinite modified BFGS trajectory on `(0, t_k)` -/

section BenchmarkTrajectory

/-- Coupled scalar state `(t_k, b_k)` generating the vertical-axis iterate coordinate `t_k` and
second diagonal Hessian approximation entry `b_k` of the benchmark modified BFGS trajectory. -/
noncomputable def benchState : ℕ → ℝ × ℝ
  | 0 => (1 / 4, 2)
  | k + 1 =>
    let t := (benchState k).1
    let b := (benchState k).2
    let tNext := t - (t + t ^ 3) / b
    let bNext := 1 + tNext ^ 2 + tNext * t + t ^ 2 + (1 / 10 : ℝ) * (t + t ^ 3)
    (tNext, bNext)

@[simp, grind =] theorem benchState_zero : benchState 0 = (1 / 4, 2) := rfl
theorem benchState_succ (k : ℕ) :
    benchState (k + 1) =
      let t := (benchState k).1; let b := (benchState k).2
      let tNext := t - (t + t ^ 3) / b
      let bNext := 1 + tNext ^ 2 + tNext * t + t ^ 2 + (1 / 10 : ℝ) * (t + t ^ 3)
      (tNext, bNext) := rfl

/-- Vertical coordinate `t_k = (benchState k).1` of the `k`-th benchmark iterate `(0, t_k)`. -/
noncomputable def benchCoord (k : ℕ) : ℝ := (benchState k).1
theorem benchCoord_def (k : ℕ) : benchCoord k = (benchState k).1 := rfl
@[simp, grind =] theorem benchCoord_zero : benchCoord 0 = 1 / 4 := rfl

/-- Curvature entry `b_k = (benchState k).2` of the `k`-th diagonal Hessian approximation
`Matrix.diagonal ![1, b_k]`. -/
noncomputable def benchCurv (k : ℕ) : ℝ := (benchState k).2
theorem benchCurv_def (k : ℕ) : benchCurv k = (benchState k).2 := rfl
@[simp, grind =] theorem benchCurv_zero : benchCurv 0 = 2 := rfl

/-- One-step recurrence formula for `benchCoord (k + 1)`. -/
theorem benchCoord_succ (k : ℕ) :
    benchCoord (k + 1) = benchCoord k - (benchCoord k + benchCoord k ^ 3) / benchCurv k := rfl

/-- One-step recurrence formula for `benchCurv (k + 1)`. -/
theorem benchCurv_succ (k : ℕ) :
    benchCurv (k + 1) =
      1 + benchCoord (k + 1) ^ 2 + benchCoord (k + 1) * benchCoord k + benchCoord k ^ 2 +
        (1 / 10 : ℝ) * (benchCoord k + benchCoord k ^ 3) := rfl

private lemma benchState_invariants (k : ℕ) :
    0 < benchCoord k ∧ benchCoord k ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ∧
      1 + benchCoord k ^ 2 < benchCurv k ∧ benchCurv k ≤ 2 := by
  induction k with
  | zero =>
    simp only [benchCoord_zero, pow_zero, mul_one, le_rfl, benchCurv_zero, true_and]; norm_num
  | succ k ih =>
    obtain ⟨ht_pos, ht_geom, hb_gt, hb_le⟩ := ih
    set t := benchCoord k; set b := benchCurv k
    set tNext := benchCoord (k + 1); set bNext := benchCurv (k + 1)
    have hb_pos : 0 < b := by nlinarith [sq_nonneg t]
    have ht_le_quarter : t ≤ 1 / 4 := by
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have htNext_fac : tNext * b = t * (b - (1 + t ^ 2)) := by
      change (t - (t + t ^ 3) / b) * b = _; field_simp [hb_pos.ne']
    have htNext_pos : 0 < tNext := by
      have hprod : 0 < tNext * b := by rw [htNext_fac]; exact mul_pos ht_pos (sub_pos.mpr hb_gt)
      nlinarith
    have htNext_half : tNext ≤ (1 / 2 : ℝ) * t := by
      have hprod : tNext * b ≤ (1 / 2 : ℝ) * t * b := by rw [htNext_fac]; nlinarith [sq_nonneg t]
      exact le_of_mul_le_mul_right hprod hb_pos
    have htNext_geom : tNext ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith
    have hbNext_gt : 1 + tNext ^ 2 < bNext := by
      change 1 + tNext ^ 2 < 1 + tNext ^ 2 + tNext * t + t ^ 2 + (1 / 10 : ℝ) * (t + t ^ 3)
      nlinarith [mul_pos htNext_pos ht_pos, sq_pos_of_pos ht_pos, pow_pos ht_pos 3]
    have hbNext_le : bNext ≤ 2 := by
      change 1 + tNext ^ 2 + tNext * t + t ^ 2 + (1 / 10 : ℝ) * (t + t ^ 3) ≤ 2
      have ht3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht_pos.le ht_le_quarter 3
      nlinarith
    exact ⟨htNext_pos, htNext_geom, hbNext_gt, hbNext_le⟩

/-- Strict positivity `0 < benchCoord k` for every iteration `k`. -/
theorem benchCoord_pos (k : ℕ) : 0 < benchCoord k := (benchState_invariants k).1

/-- Geometric contraction `benchCoord (k + 1) ≤ (1 / 2) * benchCoord k` at every step `k`. -/
theorem benchCoord_succ_le_half (k : ℕ) :
    benchCoord (k + 1) ≤ (1 / 2 : ℝ) * benchCoord k := by
  have ht_pos := benchCoord_pos k
  have hb_le := (benchState_invariants k).2.2.2
  have hb_pos : 0 < benchCurv k := by
    linarith [(benchState_invariants k).2.2.1, sq_nonneg (benchCoord k)]
  have hfac : benchCoord (k + 1) * benchCurv k =
      benchCoord k * (benchCurv k - (1 + benchCoord k ^ 2)) := by
    rw [benchCoord_succ]; field_simp [hb_pos.ne']
  have hprod : benchCoord (k + 1) * benchCurv k ≤ (1 / 2 : ℝ) * benchCoord k * benchCurv k := by
    rw [hfac]; nlinarith [sq_nonneg (benchCoord k)]
  exact le_of_mul_le_mul_right hprod hb_pos

/-- Geometric upper bound `benchCoord k ≤ (1 / 4) * (1 / 2) ^ k` for all `k`. -/
theorem benchCoord_le_geom (k : ℕ) : benchCoord k ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
  (benchState_invariants k).2.1

/-- Strict decrease `benchCoord (k + 1) < benchCoord k` for all `k`. -/
theorem benchCoord_succ_lt (k : ℕ) : benchCoord (k + 1) < benchCoord k := by
  linarith [benchCoord_succ_le_half k, benchCoord_pos k]

/-- Strict curvature lower bound `1 + benchCoord k ^ 2 < benchCurv k` for all `k`. -/
theorem one_add_sq_lt_benchCurv (k : ℕ) : 1 + benchCoord k ^ 2 < benchCurv k :=
  (benchState_invariants k).2.2.1

/-- Uniform curvature upper bound `benchCurv k ≤ 2` for all `k`. -/
theorem benchCurv_le_two (k : ℕ) : benchCurv k ≤ 2 := (benchState_invariants k).2.2.2

private lemma benchCurv_pos (k : ℕ) : 0 < benchCurv k := by
  linarith [one_add_sq_lt_benchCurv k, sq_nonneg (benchCoord k)]

/-- Iterate sequence `x^k = (0, benchCoord k)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchIter (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, benchCoord k]
theorem benchIter_def (k : ℕ) : benchIter k = WithLp.toLp 2 ![0, benchCoord k] := rfl
@[simp, grind =] theorem benchIter_ofLp_zero (k : ℕ) : (benchIter k).ofLp 0 = 0 := rfl
@[simp, grind =] theorem benchIter_ofLp_one (k : ℕ) : (benchIter k).ofLp 1 = benchCoord k := rfl

/-- Diagonal Hessian-approximation sequence `B_j^k = Matrix.diagonal ![1, benchCurv k]`. -/
noncomputable def benchHessApprox (k : ℕ) (_ : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, benchCurv k]
theorem benchHessApprox_def (k : ℕ) (j : Fin 2) :
    benchHessApprox k j = Matrix.diagonal ![1, benchCurv k] := rfl
@[simp, grind =] theorem benchHessApprox_apply (k : ℕ) (j : Fin 2) :
    benchHessApprox k j = Matrix.diagonal ![1, benchCurv k] := rfl

/-- Constant unit step-size sequence `α_k = 1`. -/
def benchStep (_ : ℕ) : ℝ := 1
theorem benchStep_def (k : ℕ) : benchStep k = 1 := rfl
@[simp, grind =] theorem benchStep_apply (k : ℕ) : benchStep k = 1 := rfl

/-- Constant symmetric simplex multiplier sequence `μ^k = ![1 / 2, 1 / 2]`. -/
noncomputable def benchMu (_ : ℕ) : Fin 2 → ℝ := ![1 / 2, 1 / 2]
theorem benchMu_def (k : ℕ) : benchMu k = ![1 / 2, 1 / 2] := rfl
@[simp, grind =] theorem benchMu_zero (k : ℕ) : benchMu k 0 = 1 / 2 := rfl
@[simp, grind =] theorem benchMu_one (k : ℕ) : benchMu k 1 = 1 / 2 := rfl

/-- Constant regularization parameter sequence `ϑ_k = 1 / 10`. -/
noncomputable def benchTheta (_ : ℕ) : ℝ := 1 / 10
theorem benchTheta_def (k : ℕ) : benchTheta k = 1 / 10 := rfl
@[simp, grind =] theorem benchTheta_apply (k : ℕ) : benchTheta k = 1 / 10 := rfl

private lemma posDef_benchHessApprox (k : ℕ) (j : Fin 2) : (benchHessApprox k j).PosDef :=
  posDef_diagonal_fin2 zero_lt_one (benchCurv_pos k)

private lemma benchMu_mem_stdSimplexSet (k : ℕ) : benchMu k ∈ stdSimplexSet 2 := by
  rw [mem_stdSimplexSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp
  · rw [Fin.sum_univ_two]; norm_num

private lemma paramBenchObj_axis_eq (κ t : ℝ) (j : Fin 2) :
    paramBenchObj κ (WithLp.toLp 2 ![0, t]) j =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> (simp [paramBenchObj]; ring)

private lemma gradient_paramBenchObj_axis (κ t : ℝ) :
    gradient (fun y ↦ paramBenchObj κ y 0) (WithLp.toLp 2 ![0, t]) =
      WithLp.toLp 2 ![-1, t + t ^ 3] ∧
    gradient (fun y ↦ paramBenchObj κ y 1) (WithLp.toLp 2 ![0, t]) =
      WithLp.toLp 2 ![1, t + t ^ 3] := by
  rw [gradient_paramBenchObj, gradient_paramBenchObj]
  refine ⟨?_, ?_⟩ <;> (ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp)

private lemma not_isParetoCritical_paramBenchObj_benchIter (κ : ℝ) (k : ℕ) :
    ¬ IsParetoCritical (paramBenchObj κ) (benchIter k) := by
  rw [isParetoCritical_iff_gradient]
  rintro ⟨w, _, hw_sum, hw_zero⟩
  rw [Fin.sum_univ_two] at hw_sum hw_zero
  rw [benchIter_def, (gradient_paramBenchObj_axis κ (benchCoord k)).1,
    (gradient_paramBenchObj_axis κ (benchCoord k)).2] at hw_zero
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hw_zero
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at h1
  have ht := benchCoord_pos k
  have hpos : 0 < benchCoord k + benchCoord k ^ 3 := by positivity
  nlinarith

/-- Every iterate `benchIter k` is non-Pareto-critical for `nonconvexBenchObj`. -/
theorem not_isParetoCritical_nonconvexBenchObj_benchIter (k : ℕ) :
    ¬ IsParetoCritical nonconvexBenchObj (benchIter k) := by
  rw [nonconvexBenchObj_eq_param]; exact not_isParetoCritical_paramBenchObj_benchIter 2 k

/-- Every iterate `benchIter k` is non-Pareto-critical for `strictConvexBenchObj`. -/
theorem not_isParetoCritical_strictConvexBenchObj_benchIter (k : ℕ) :
    ¬ IsParetoCritical strictConvexBenchObj (benchIter k) := by
  rw [strictConvexBenchObj_eq_param]; exact not_isParetoCritical_paramBenchObj_benchIter 0 k

private lemma quasiNewtonDir_and_val_paramBenchObj (κ : ℝ) (k : ℕ) :
    quasiNewtonDir (paramBenchObj κ) (benchHessApprox k) (benchIter k) =
      WithLp.toLp 2 ![0, -(benchCoord k + benchCoord k ^ 3) / benchCurv k] ∧
    quasiNewtonVal (paramBenchObj κ) (benchHessApprox k) (benchIter k) =
      -(benchCoord k + benchCoord k ^ 3) ^ 2 / (2 * benchCurv k) := by
  set t := benchCoord k; set b := benchCurv k
  have hb_pos : 0 < b := benchCurv_pos k
  obtain ⟨hg0, hg1⟩ := gradient_paramBenchObj_axis κ t
  let dStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(t + t ^ 3) / b]
  have hterm : ∀ j (d : EuclideanSpace ℝ (Fin 2)),
      ⟪gradient (fun y ↦ paramBenchObj κ y j) (benchIter k), d⟫_ℝ +
        (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (benchHessApprox k j *ᵥ d.ofLp)) =
      (if j = 0 then -d.ofLp 0 else d.ofLp 0) + (t + t ^ 3) * d.ofLp 1 +
        (1 / 2 : ℝ) * (d.ofLp 0 ^ 2 + b * d.ofLp 1 ^ 2) := fun j d ↦ by
    rw [inner_fin2_eq, benchHessApprox_def, dotProduct_diagonal_mulVec_fin2, benchIter_def]
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [hg0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, t, b]; ring
    · rw [hg1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero_fin2, ↓reduceIte, t, b]
      ring
  have hdStar_j : ∀ j, ⟪gradient (fun y ↦ paramBenchObj κ y j) (benchIter k), dStar⟫_ℝ +
      (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (benchHessApprox k j *ᵥ dStar.ofLp)) =
      -(t + t ^ 3) ^ 2 / (2 * b) := fun j ↦ by
    rw [hterm j dStar]
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp only [dStar, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
      field_simp [hb_pos.ne']; ring
    · simp only [dStar, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero_fin2, ↓reduceIte]
      field_simp [hb_pos.ne']; ring
  have hdStar_val : quasiNewtonSubObj (paramBenchObj κ) (benchHessApprox k) (benchIter k) dStar =
      -(t + t ^ 3) ^ 2 / (2 * b) := by
    rw [quasiNewtonSubObj_apply]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro j _; exact (hdStar_j j).le
    · have hle := Finset.le_sup' (f := fun j : Fin 2 ↦
        ⟪gradient (fun y ↦ paramBenchObj κ y j) (benchIter k), dStar⟫_ℝ +
          (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (benchHessApprox k j *ᵥ dStar.ofLp)))
        (Finset.mem_univ (0 : Fin 2))
      linarith [hdStar_j 0]
  have hmin : IsMinOn (quasiNewtonSubObj (paramBenchObj κ) (benchHessApprox k) (benchIter k))
      Set.univ dStar := by
    intro d _
    change quasiNewtonSubObj (paramBenchObj κ) (benchHessApprox k) (benchIter k) dStar ≤
      quasiNewtonSubObj (paramBenchObj κ) (benchHessApprox k) (benchIter k) d
    rw [hdStar_val, quasiNewtonSubObj_apply]
    have hquad_d1 : -(t + t ^ 3) ^ 2 / (2 * b) ≤
        (t + t ^ 3) * d.ofLp 1 + (1 / 2 : ℝ) * b * d.ofLp 1 ^ 2 := by
      have hsq : 0 ≤ (b * d.ofLp 1 + (t + t ^ 3)) ^ 2 / (2 * b) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (t + t ^ 3) * d.ofLp 1 + (1 / 2 : ℝ) * b * d.ofLp 1 ^ 2 -
          (-(t + t ^ 3) ^ 2 / (2 * b)) = (b * d.ofLp 1 + (t + t ^ 3)) ^ 2 / (2 * b) := by
        field_simp [hb_pos.ne']; ring
      linarith
    rcases le_total (d.ofLp 0) 0 with hd0 | hd0
    · have hle0 := Finset.le_sup' (f := fun j : Fin 2 ↦
        ⟪gradient (fun y ↦ paramBenchObj κ y j) (benchIter k), d⟫_ℝ +
          (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (benchHessApprox k j *ᵥ d.ofLp))) (Finset.mem_univ 0)
      rw [hterm 0 d] at hle0; simp only [↓reduceIte] at hle0
      nlinarith [sq_nonneg (d.ofLp 0)]
    · have hle1 := Finset.le_sup' (f := fun j : Fin 2 ↦
        ⟪gradient (fun y ↦ paramBenchObj κ y j) (benchIter k), d⟫_ℝ +
          (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (benchHessApprox k j *ᵥ d.ofLp))) (Finset.mem_univ 1)
      rw [hterm 1 d] at hle1; simp only [one_ne_zero_fin2, ↓reduceIte] at hle1
      nlinarith [sq_nonneg (d.ofLp 0)]
  have hdir := (quasiNewtonDir_unique (posDef_benchHessApprox k) hmin).symm
  exact ⟨hdir, by rw [quasiNewtonVal_def, hdir, hdStar_val]⟩

/-- Exact quasi-Newton search direction of `nonconvexBenchObj` at `benchIter k` with
`benchHessApprox k`. -/
theorem quasiNewtonDir_nonconvexBenchObj_benchIter (k : ℕ) :
    quasiNewtonDir nonconvexBenchObj (benchHessApprox k) (benchIter k) =
      WithLp.toLp 2 ![0, -(benchCoord k + benchCoord k ^ 3) / benchCurv k] := by
  rw [nonconvexBenchObj_eq_param]; exact (quasiNewtonDir_and_val_paramBenchObj 2 k).1

/-- Exact quasi-Newton search direction of `strictConvexBenchObj` at `benchIter k` with
`benchHessApprox k`. -/
theorem quasiNewtonDir_strictConvexBenchObj_benchIter (k : ℕ) :
    quasiNewtonDir strictConvexBenchObj (benchHessApprox k) (benchIter k) =
      WithLp.toLp 2 ![0, -(benchCoord k + benchCoord k ^ 3) / benchCurv k] := by
  rw [strictConvexBenchObj_eq_param]; exact (quasiNewtonDir_and_val_paramBenchObj 0 k).1

private lemma isQuasiNewtonKKTMultiplier_paramBenchObj (κ : ℝ) (k : ℕ) :
    IsQuasiNewtonKKTMultiplier (paramBenchObj κ) (benchHessApprox k) (benchIter k) (benchMu k) := by
  obtain ⟨hdir, hval⟩ := quasiNewtonDir_and_val_paramBenchObj κ k
  obtain ⟨hg0, hg1⟩ := gradient_paramBenchObj_axis κ (benchCoord k)
  have hb_pos : 0 < benchCurv k := benchCurv_pos k
  rw [isQuasiNewtonKKTMultiplier_iff]
  refine ⟨benchMu_mem_stdSimplexSet k, ?_, fun j ↦ ?_⟩
  · have hsumB : (∑ j, benchMu k j • benchHessApprox k j) = Matrix.diagonal ![1, benchCurv k] := by
      rw [Fin.sum_univ_two]
      ext i l; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one l with rfl | rfl <;> simp <;> ring
    rw [hsumB, hdir, diagonal_mulVec_fin2, Fin.sum_univ_two, benchIter_def, hg0, hg1]
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, benchMu_zero, benchMu_one, smul_eq_mul]
      field_simp [hb_pos.ne']; ring
  · rw [hdir, hval, inner_fin2_eq, benchHessApprox_def, dotProduct_diagonal_mulVec_fin2,
      benchIter_def]
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [hg0]; simp; field_simp [hb_pos.ne']; ring
    · rw [hg1]; simp; field_simp [hb_pos.ne']; ring

/-- `benchMu k = ![1 / 2, 1 / 2]` is a Karush–Kuhn–Tucker multiplier for the quasi-Newton
subproblem of `nonconvexBenchObj` at `benchIter k`. -/
theorem isQuasiNewtonKKTMultiplier_nonconvexBenchObj_benchMu (k : ℕ) :
    IsQuasiNewtonKKTMultiplier nonconvexBenchObj (benchHessApprox k) (benchIter k) (benchMu k) := by
  rw [nonconvexBenchObj_eq_param]; exact isQuasiNewtonKKTMultiplier_paramBenchObj 2 k

/-- `benchMu k = ![1 / 2, 1 / 2]` is a Karush–Kuhn–Tucker multiplier for the quasi-Newton
subproblem of `strictConvexBenchObj` at `benchIter k`. -/
theorem isQuasiNewtonKKTMultiplier_strictConvexBenchObj_benchMu (k : ℕ) :
    IsQuasiNewtonKKTMultiplier strictConvexBenchObj
      (benchHessApprox k) (benchIter k) (benchMu k) := by
  rw [strictConvexBenchObj_eq_param]; exact isQuasiNewtonKKTMultiplier_paramBenchObj 0 k

private lemma neg_sum_benchMu_eq_steepestDescentDirAt_paramBenchObj (κ : ℝ) (k : ℕ) :
    -(∑ i, benchMu k i • gradient (fun y ↦ paramBenchObj κ y i) (benchIter k)) =
      steepestDescentDirAt (paramBenchObj κ) (benchIter k) := by
  set t := benchCoord k
  obtain ⟨hg0, hg1⟩ := gradient_paramBenchObj_axis κ t
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(t + t ^ 3)]
  have hsum : -(∑ i, benchMu k i • gradient (fun y ↦ paramBenchObj κ y i) (benchIter k)) = v := by
    rw [Fin.sum_univ_two, benchIter_def, hg0, hg1]
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [v, t]; ring
  rw [hsum, steepestDescentDirAt_def, eq_comm, steepestDescentDir_eq_iff]
  refine ⟨mem_convexHull_range_iff_simplex.mpr ⟨benchMu k, fun i ↦ ?_, ?_, ?_⟩, fun j ↦ ?_⟩
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two, benchIter_def, hg0, hg1]
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [v, t]; ring
  · rw [inner_fin2_eq, norm_sq_fin2_eq, benchIter_def]
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [hg0]; simp only [v, t, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
    · rw [hg1]; simp only [v, t, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith

/-- `benchMu k = ![1 / 2, 1 / 2]` simultaneously realizes the steepest-descent convex-combination
representation `-(∑ i, benchMu k i • ∇F_i(x^k)) = steepestDescentDirAt F (x^k)` for
`nonconvexBenchObj`. -/
theorem neg_sum_benchMu_gradient_nonconvexBenchObj_eq_steepestDescentDirAt (k : ℕ) :
    -(∑ i, benchMu k i • gradient (fun y ↦ nonconvexBenchObj y i) (benchIter k)) =
      steepestDescentDirAt nonconvexBenchObj (benchIter k) := by
  rw [nonconvexBenchObj_eq_param]; exact neg_sum_benchMu_eq_steepestDescentDirAt_paramBenchObj 2 k

/-- `benchMu k = ![1 / 2, 1 / 2]` simultaneously realizes the steepest-descent convex-combination
representation `-(∑ i, benchMu k i • ∇F_i(x^k)) = steepestDescentDirAt F (x^k)` for
`strictConvexBenchObj`. -/
theorem neg_sum_benchMu_gradient_strictConvexBenchObj_eq_steepestDescentDirAt (k : ℕ) :
    -(∑ i, benchMu k i • gradient (fun y ↦ strictConvexBenchObj y i) (benchIter k)) =
      steepestDescentDirAt strictConvexBenchObj (benchIter k) := by
  rw [strictConvexBenchObj_eq_param]
  exact neg_sum_benchMu_eq_steepestDescentDirAt_paramBenchObj 0 k

private lemma maxDirDeriv_paramBenchObj_axis (κ t s : ℝ) :
    maxDirDeriv (paramBenchObj κ) (WithLp.toLp 2 ![0, t]) (WithLp.toLp 2 ![0, s]) =
      (t + t ^ 3) * s := by
  obtain ⟨hg0, hg1⟩ := gradient_paramBenchObj_axis κ t
  rw [maxDirDeriv_apply]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro j _
    rw [inner_fin2_eq]
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [hg0]; simp
    · rw [hg1]; simp
  · have hle := Finset.le_sup' (f := fun j : Fin 2 ↦
      ⟪gradient (fun y ↦ paramBenchObj κ y j) (WithLp.toLp 2 ![0, t]),
        WithLp.toLp 2 ![0, s]⟫_ℝ) (Finset.mem_univ 0)
    have h0 : ⟪gradient (fun y ↦ paramBenchObj κ y 0) (WithLp.toLp 2 ![0, t]),
        WithLp.toLp 2 ![0, s]⟫_ℝ = (t + t ^ 3) * s := by
      rw [inner_fin2_eq, hg0]; simp
    linarith

private lemma isMultiobjectiveWolfeStep_paramBenchObj (κ : ℝ) (k : ℕ) :
    IsMultiobjectiveWolfeStep (paramBenchObj κ) (1 / 4) (3 / 4) (benchIter k)
      (quasiNewtonDir (paramBenchObj κ) (benchHessApprox k) (benchIter k)) 1 := by
  set t := benchCoord k
  set tNext := benchCoord (k + 1)
  set s := -(t + t ^ 3) / benchCurv k
  have ht_pos : 0 < t := benchCoord_pos k
  have htNext_pos : 0 < tNext := benchCoord_pos (k + 1)
  have htNext_half : tNext ≤ (1 / 2 : ℝ) * t := benchCoord_succ_le_half k
  have hs_eq : s = tNext - t := by dsimp [s, tNext, t]; rw [benchCoord_succ]; ring
  have hs_neg : s < 0 := by rw [hs_eq]; linarith [benchCoord_succ_lt k]
  have hdir : quasiNewtonDir (paramBenchObj κ) (benchHessApprox k) (benchIter k) =
      WithLp.toLp 2 ![0, s] := (quasiNewtonDir_and_val_paramBenchObj κ k).1
  have hstep : benchIter k + (1 : ℝ) • WithLp.toLp 2 ![0, s] = WithLp.toLp 2 ![0, tNext] := by
    rw [one_smul, benchIter_def, hs_eq]
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp
    · simp [t]
  rw [hdir, isMultiobjectiveWolfeStep_iff]
  have hD_k : maxDirDeriv (paramBenchObj κ) (benchIter k) (WithLp.toLp 2 ![0, s]) =
      (t + t ^ 3) * s := by rw [benchIter_def]; exact maxDirDeriv_paramBenchObj_axis κ t s
  have hD_next : maxDirDeriv (paramBenchObj κ) (WithLp.toLp 2 ![0, tNext]) (WithLp.toLp 2 ![0, s]) =
      (tNext + tNext ^ 3) * s := maxDirDeriv_paramBenchObj_axis κ tNext s
  refine ⟨zero_lt_one, fun j ↦ ?_, ?_⟩
  · rw [hstep, hD_k, benchIter_def, paramBenchObj_axis_eq κ tNext j, paramBenchObj_axis_eq κ t j,
      hs_eq]
    have hfac : ((1 / 2 : ℝ) + (1 / 2 : ℝ) * tNext ^ 2 + (1 / 4 : ℝ) * tNext ^ 4) -
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4 +
          (1 / 4 : ℝ) * 1 * ((t + t ^ 3) * (tNext - t))) =
        (tNext - t) * ((1 / 2 : ℝ) * tNext + (1 / 4 : ℝ) * t + (1 / 4 : ℝ) * tNext ^ 3 +
          (1 / 4 : ℝ) * tNext ^ 2 * t + (1 / 4 : ℝ) * tNext * t ^ 2) := by ring
    have hpos_fac : 0 < (1 / 2 : ℝ) * tNext + (1 / 4 : ℝ) * t + (1 / 4 : ℝ) * tNext ^ 3 +
        (1 / 4 : ℝ) * tNext ^ 2 * t + (1 / 4 : ℝ) * tNext * t ^ 2 := by positivity
    have hdiff_neg : tNext - t < 0 := sub_neg.mpr (benchCoord_succ_lt k)
    have hneg_prod := mul_neg_of_neg_of_pos hdiff_neg hpos_fac
    linarith
  · rw [hstep, hD_k, hD_next]
    have htNext3 : tNext ^ 3 ≤ (1 / 8 : ℝ) * t ^ 3 :=
      (pow_le_pow_left₀ htNext_pos.le htNext_half 3).trans_eq (by ring)
    have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
    have hsum_le : tNext + tNext ^ 3 ≤ (3 / 4 : ℝ) * (t + t ^ 3) := by linarith
    have hmul := mul_le_mul_of_nonpos_right hsum_le hs_neg.le
    linarith

/-- Unit step `α = 1` satisfies the multiobjective standard Wolfe conditions (`ρ = 1 / 4`,
`σ = 3 / 4`) for `nonconvexBenchObj` at every iterate `benchIter k`. -/
theorem isMultiobjectiveWolfeStep_nonconvexBenchObj_benchIter (k : ℕ) :
    IsMultiobjectiveWolfeStep nonconvexBenchObj (1 / 4) (3 / 4) (benchIter k)
      (quasiNewtonDir nonconvexBenchObj (benchHessApprox k) (benchIter k)) 1 := by
  rw [nonconvexBenchObj_eq_param]; exact isMultiobjectiveWolfeStep_paramBenchObj 2 k

/-- Unit step `α = 1` satisfies the multiobjective standard Wolfe conditions (`ρ = 1 / 4`,
`σ = 3 / 4`) for `strictConvexBenchObj` at every iterate `benchIter k`. -/
theorem isMultiobjectiveWolfeStep_strictConvexBenchObj_benchIter (k : ℕ) :
    IsMultiobjectiveWolfeStep strictConvexBenchObj (1 / 4) (3 / 4) (benchIter k)
      (quasiNewtonDir strictConvexBenchObj (benchHessApprox k) (benchIter k)) 1 := by
  rw [strictConvexBenchObj_eq_param]; exact isMultiobjectiveWolfeStep_paramBenchObj 0 k

private lemma mbfgsRegParam_and_gamma_paramBenchObj (κ : ℝ) (k : ℕ) (j : Fin 2) :
    mbfgsRegParam (paramBenchObj κ) (benchIter k) (benchIter (k + 1))
      (benchMu k) (benchTheta k) j =
      (1 / 10 : ℝ) * (benchCoord k + benchCoord k ^ 3) ∧
    mbfgsGamma (paramBenchObj κ) (benchIter k) (benchIter (k + 1))
      (benchMu k) (benchTheta k) j =
      WithLp.toLp 2 ![0, benchCurv (k + 1) * (benchCoord (k + 1) - benchCoord k)] := by
  set t := benchCoord k; set tNext := benchCoord (k + 1); set s := tNext - t
  have ht_pos : 0 < t := benchCoord_pos k
  have htNext_pos : 0 < tNext := benchCoord_pos (k + 1)
  have hs_ne : s ≠ 0 := sub_ne_zero.mpr (benchCoord_succ_lt k).ne
  have hs_vec : benchIter (k + 1) - benchIter k = WithLp.toLp 2 ![0, s] := by
    rw [benchIter_def, benchIter_def]
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [s, t, tNext]
  have hy_vec : gradient (fun y ↦ paramBenchObj κ y j) (benchIter (k + 1)) -
      gradient (fun y ↦ paramBenchObj κ y j) (benchIter k) =
      WithLp.toLp 2 ![0, (1 + tNext ^ 2 + tNext * t + t ^ 2) * s] := by
    rw [benchIter_def, benchIter_def]
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [(gradient_paramBenchObj_axis κ tNext).1, (gradient_paramBenchObj_axis κ t).1]
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp
      · simp [s, t, tNext]; ring
    · rw [(gradient_paramBenchObj_axis κ tNext).2, (gradient_paramBenchObj_axis κ t).2]
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp
      · simp [s, t, tNext]; ring
  have heta : mbfgsEta (paramBenchObj κ) (benchIter k) (benchIter (k + 1)) j =
      1 + tNext ^ 2 + tNext * t + t ^ 2 := by
    rw [mbfgsEta_apply, hy_vec, hs_vec, inner_fin2_eq, norm_sq_fin2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs_ne]; ring
  have hmax0 : max (-mbfgsEta (paramBenchObj κ) (benchIter k) (benchIter (k + 1)) j) 0 = 0 := by
    rw [heta, max_eq_right_iff]
    nlinarith [sq_nonneg tNext, sq_nonneg t, mul_pos htNext_pos ht_pos]
  have hsum_grad : ∑ i, benchMu k i • gradient (fun y ↦ paramBenchObj κ y i) (benchIter k) =
      WithLp.toLp 2 ![0, t + t ^ 3] := by
    rw [Fin.sum_univ_two, benchIter_def, (gradient_paramBenchObj_axis κ t).1,
      (gradient_paramBenchObj_axis κ t).2]
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [t]; ring
  have hnorm_sum :
      ‖∑ i, benchMu k i • gradient (fun y ↦ paramBenchObj κ y i) (benchIter k)‖ = t + t ^ 3 := by
    set u := ∑ i, benchMu k i • gradient (fun y ↦ paramBenchObj κ y i) (benchIter k)
    have hsq : ‖u‖ ^ 2 = (t + t ^ 3) ^ 2 := by rw [hsum_grad, norm_sq_fin2_eq]; simp
    have hpos : 0 ≤ t + t ^ 3 := by positivity
    nlinarith [norm_nonneg u]
  have hreg : mbfgsRegParam (paramBenchObj κ) (benchIter k) (benchIter (k + 1))
      (benchMu k) (benchTheta k) j = (1 / 10 : ℝ) * (t + t ^ 3) := by
    rw [mbfgsRegParam_apply, hmax0, zero_add, benchTheta_apply, hnorm_sum]
  refine ⟨hreg, ?_⟩
  rw [mbfgsGamma_apply, hy_vec, hs_vec, hreg]
  ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, benchCurv_succ, t, tNext, s]
    ring

private lemma bfgsUpdate_paramBenchObj_benchHessApprox (κ : ℝ) (k : ℕ) (j : Fin 2) :
    Optimization.bfgsUpdate (benchHessApprox k j) (benchIter (k + 1) - benchIter k).ofLp
      (mbfgsGamma (paramBenchObj κ) (benchIter k) (benchIter (k + 1))
        (benchMu k) (benchTheta k) j).ofLp = benchHessApprox (k + 1) j := by
  rw [(mbfgsRegParam_and_gamma_paramBenchObj κ k j).2]
  set s := benchCoord (k + 1) - benchCoord k
  set b := benchCurv k; set bNext := benchCurv (k + 1)
  have hs_ne : s ≠ 0 := sub_ne_zero.mpr (benchCoord_succ_lt k).ne
  have hb_ne : b ≠ 0 := (benchCurv_pos k).ne'
  have hbNext_ne : bNext ≠ 0 := (benchCurv_pos (k + 1)).ne'
  have hs_ofLp : (benchIter (k + 1) - benchIter k).ofLp = ![0, s] := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [s]
  rw [hs_ofLp, WithLp.ofLp_toLp, benchHessApprox_def, benchHessApprox_def]
  have hmul : Matrix.diagonal ![1, b] *ᵥ ![0, s] = ![0, b * s] := by
    rw [diagonal_mulVec_fin2]; simp
  have hden1 : (![0, s] : Fin 2 → ℝ) ⬝ᵥ (Matrix.diagonal ![1, b] *ᵥ ![0, s]) = b * s ^ 2 := by
    rw [dotProduct_diagonal_mulVec_fin2]; simp; ring
  have hden2 : (![0, bNext * s] : Fin 2 → ℝ) ⬝ᵥ ![0, s] = bNext * s ^ 2 := by
    rw [dotProduct, Fin.sum_univ_two]; simp; ring
  ext i l
  rw [Optimization.bfgsUpdate_apply, hden1, hden2, hmul]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one l with rfl | rfl
  · simp
  · simp
  · simp
  · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    change b - 1 / (b * s ^ 2) * (b * s * (b * s)) +
      1 / (bNext * s ^ 2) * (bNext * s * (bNext * s)) = bNext
    field_simp [hb_ne, hbNext_ne, hs_ne]; ring

/-- Exact modified BFGS matrix update identity at iteration `k` for `nonconvexBenchObj`. -/
theorem bfgsUpdate_nonconvexBenchObj_benchHessApprox (k : ℕ) (j : Fin 2) :
    Optimization.bfgsUpdate (benchHessApprox k j) (benchIter (k + 1) - benchIter k).ofLp
      (mbfgsGamma nonconvexBenchObj (benchIter k) (benchIter (k + 1))
        (benchMu k) (benchTheta k) j).ofLp = benchHessApprox (k + 1) j := by
  rw [nonconvexBenchObj_eq_param]; exact bfgsUpdate_paramBenchObj_benchHessApprox 2 k j

/-- Exact modified BFGS matrix update identity at iteration `k` for `strictConvexBenchObj`. -/
theorem bfgsUpdate_strictConvexBenchObj_benchHessApprox (k : ℕ) (j : Fin 2) :
    Optimization.bfgsUpdate (benchHessApprox k j) (benchIter (k + 1) - benchIter k).ofLp
      (mbfgsGamma strictConvexBenchObj (benchIter k) (benchIter (k + 1))
        (benchMu k) (benchTheta k) j).ofLp = benchHessApprox (k + 1) j := by
  rw [strictConvexBenchObj_eq_param]; exact bfgsUpdate_paramBenchObj_benchHessApprox 0 k j

private lemma isMBFGSSequence_paramBenchObj (κ : ℝ) :
    IsMBFGSSequence (paramBenchObj κ) (1 / 4) (3 / 4) (1 / 20) (3 / 20)
      benchIter benchHessApprox benchStep benchMu benchTheta :=
  IsMBFGSSequence.of_mem_Ioo
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (posDef_benchHessApprox 0)
    (not_isParetoCritical_paramBenchObj_benchIter κ)
    (fun k ↦ by rw [benchStep_apply]; exact isMultiobjectiveWolfeStep_paramBenchObj κ k)
    (fun k _ ↦ benchStep_apply k)
    (fun k ↦ by
      rw [(quasiNewtonDir_and_val_paramBenchObj κ k).1, benchStep_apply, one_smul,
        benchIter_def, benchIter_def, benchCoord_succ]
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply]; ring)
    benchMu_mem_stdSimplexSet
    (fun k ↦ by rw [benchTheta_apply]; exact ⟨by norm_num, by norm_num⟩)
    (fun k j ↦ (bfgsUpdate_paramBenchObj_benchHessApprox κ k j).symm)

/-- The explicit infinite trajectory `(benchIter, benchHessApprox, benchStep, benchMu, benchTheta)`
is a valid modified BFGS execution sequence on the nonconvex two-objective benchmark
`nonconvexBenchObj` with parameters `ρ = 1 / 4`, `σ = 3 / 4`, `ϑMin = 1 / 20`, and
`ϑMax = 3 / 20`. -/
theorem isMBFGSSequence_nonconvexBench :
    IsMBFGSSequence nonconvexBenchObj (1 / 4) (3 / 4) (1 / 20) (3 / 20)
      benchIter benchHessApprox benchStep benchMu benchTheta := by
  rw [nonconvexBenchObj_eq_param]; exact isMBFGSSequence_paramBenchObj 2

/-- The explicit infinite trajectory `(benchIter, benchHessApprox, benchStep, benchMu, benchTheta)`
is a valid modified BFGS execution sequence on the strictly convex two-objective benchmark
`strictConvexBenchObj` with parameters `ρ = 1 / 4`, `σ = 3 / 4`, `ϑMin = 1 / 20`, and
`ϑMax = 3 / 20`. -/
theorem isMBFGSSequence_strictConvexBench :
    IsMBFGSSequence strictConvexBenchObj (1 / 4) (3 / 4) (1 / 20) (3 / 20)
      benchIter benchHessApprox benchStep benchMu benchTheta := by
  rw [strictConvexBenchObj_eq_param]; exact isMBFGSSequence_paramBenchObj 0

/-- Convergence of the benchmark iterate sequence `benchIter` to the Pareto optimal point `0`. -/
theorem tendsto_benchIter_zero : Filter.Tendsto benchIter Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm (a := fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) (fun k ↦ ?_) ?_
  · have ht_pos : 0 ≤ benchCoord k := (benchCoord_pos k).le
    have hnorm : ‖benchIter k‖ = benchCoord k := by
      have hsq : ‖benchIter k‖ ^ 2 = benchCoord k ^ 2 := by rw [norm_sq_fin2_eq]; simp
      nlinarith [norm_nonneg (benchIter k)]
    rw [hnorm]; exact benchCoord_le_geom k
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 4 : ℝ)

private lemma summable_mbfgsRegParam_paramBenchObj (κ : ℝ) (j : Fin 2) :
    Summable fun k ↦ mbfgsRegParam (paramBenchObj κ) (benchIter k) (benchIter (k + 1))
      (benchMu k) (benchTheta k) j := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 20 : ℝ)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · rw [(mbfgsRegParam_and_gamma_paramBenchObj κ k j).1]
    have ht := benchCoord_pos k; positivity
  · rw [(mbfgsRegParam_and_gamma_paramBenchObj κ k j).1]
    have ht_pos := benchCoord_pos k
    have ht_geom := benchCoord_le_geom k
    have ht_quarter : benchCoord k ≤ 1 / 4 := by
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have ht3 : benchCoord k ^ 3 ≤ benchCoord k := by nlinarith [sq_nonneg (benchCoord k)]
    linarith

/-- Summability of the regularization parameters `r_j^k` along the benchmark trajectory for
`nonconvexBenchObj`. -/
theorem summable_mbfgsRegParam_nonconvexBench :
    ∀ j, Summable fun k ↦
      mbfgsRegParam nonconvexBenchObj (benchIter k) (benchIter (k + 1))
        (benchMu k) (benchTheta k) j := by
  rw [nonconvexBenchObj_eq_param]; exact summable_mbfgsRegParam_paramBenchObj 2

/-- Summability of the regularization parameters `r_j^k` along the benchmark trajectory for
`strictConvexBenchObj`. -/
theorem summable_mbfgsRegParam_strictConvexBench :
    ∀ j, Summable fun k ↦
      mbfgsRegParam strictConvexBenchObj (benchIter k) (benchIter (k + 1))
        (benchMu k) (benchTheta k) j := by
  rw [strictConvexBenchObj_eq_param]; exact summable_mbfgsRegParam_paramBenchObj 0

/-- Uniform Euclidean operator-norm boundedness of the Hessian approximation sequence
`k ↦ benchHessApprox k j` for every objective `j`. -/
theorem isBounded_range_benchHessApprox :
    ∀ j, Bornology.IsBounded (Set.range fun k ↦ benchHessApprox k j) := by
  intro j
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [benchHessApprox_def]
  refine norm_diagonal_fin2_le (by norm_num) (by norm_num) ?_
  rw [abs_of_pos (benchCurv_pos k)]
  exact benchCurv_le_two k

/-- Uniform Euclidean operator-norm boundedness of the inverse Hessian approximation sequence
`k ↦ (benchHessApprox k j)⁻¹` for every objective `j`. -/
theorem isBounded_range_inv_benchHessApprox :
    ∀ j, Bornology.IsBounded (Set.range fun k ↦ (benchHessApprox k j)⁻¹) := by
  intro j
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hb_gt1 : 1 < benchCurv k := by
    linarith [one_add_sq_lt_benchCurv k, sq_nonneg (benchCoord k)]
  have hb_pos : 0 < benchCurv k := zero_lt_one.trans hb_gt1
  have hinv : (benchHessApprox k j)⁻¹ = Matrix.diagonal ![1, (benchCurv k)⁻¹] := by
    rw [benchHessApprox_def]
    refine Matrix.inv_eq_right_inv ?_
    ext i l; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one l with rfl | rfl <;> simp [Matrix.mul_apply, hb_pos.ne']
  rw [hinv]
  refine norm_diagonal_fin2_le zero_le_one (by norm_num) ?_
  rw [abs_of_pos (inv_pos.mpr hb_pos)]
  exact inv_le_one_of_one_le₀ hb_gt1.le

end BenchmarkTrajectory

end Papers.arxiv_2307_08429
