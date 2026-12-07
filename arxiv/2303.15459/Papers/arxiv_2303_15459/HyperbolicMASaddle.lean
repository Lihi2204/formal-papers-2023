module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.HyperbolicMAFirstOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Saddle Potential Non-Vacuity Witness for Hyperbolic Monge–Ampère

Concrete non-vacuity witness on the planar unit ball using `u(x) = (x₀² - x₁²) / 2` for both
`IsHyperbolicMASolution` and `IsFirstOrderHyperbolicMASystem` (`arXiv:2303.15459`), under
standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2303_15459.saddlePotential`, `saddlePotential_def`, `saddlePotential_apply`,
  `contDiff_saddlePotential`, `gradient_saddlePotential`, `mongeAmpereDet_saddlePotential`.
* `Papers.arxiv_2303_15459.isHyperbolicMASolution_saddlePotential` and
  `Papers.arxiv_2303_15459.isFirstOrderHyperbolicMASystem_gradient_saddlePotential`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open Set Metric

/-! ### Non-vacuity witness: concrete saddle solution on the unit ball -/

section SaddleWitness

/-- Concrete hyperbolic saddle potential `u(x) = x₀² / 2 - x₁² / 2` on `ℝ²`. -/
def saddlePotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / 2 - (x 1) ^ 2 / 2

/-- Function-level unfolding equality for `saddlePotential`. -/
theorem saddlePotential_def :
    saddlePotential = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 / 2 - (x 1) ^ 2 / 2 := by
  ext x
  rw [saddlePotential]

/-- Pointwise evaluation of `saddlePotential`. -/
@[simp, grind =]
theorem saddlePotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddlePotential x = (x 0) ^ 2 / 2 - (x 1) ^ 2 / 2 := by
  rw [saddlePotential]

private def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordProj i v = v i :=
  rfl

/-- `saddlePotential` is smooth (`C^ω`) on all of `ℝ²`. -/
theorem contDiff_saddlePotential : ContDiff ℝ ⊤ saddlePotential := by
  have h0 : ContDiff ℝ ⊤ (coordProj 0) := (coordProj 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordProj 1) := (coordProj 1).contDiff
  exact ((h0.pow 2).div_const 2).sub ((h1.pow 2).div_const 2)

private def saddleGradMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (coordProj 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
    (coordProj 1).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma saddleGradMap_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    saddleGradMap x i = if i = 0 then x 0 else -(x 1) := by
  fin_cases i <;>
    simp [saddleGradMap, coordProj_apply]

private lemma saddleGradMap_eq_toLp (x : EuclideanSpace ℝ (Fin 2)) :
    saddleGradMap x = WithLp.toLp 2 ![x 0, -(x 1)] := by
  ext i
  fin_cases i <;> simp [saddleGradMap_apply]

/-- Explicit gradient of `saddlePotential`: `∇ u (x₀, x₁) = (x₀, -x₁)`. -/
theorem gradient_saddlePotential (x : EuclideanSpace ℝ (Fin 2)) :
    gradient saddlePotential x = WithLp.toLp 2 ![x 0, -(x 1)] := by
  rw [← saddleGradMap_eq_toLp]
  have hfd : HasFDerivAt saddlePotential
      ((x 0) • coordProj 0 - (x 1) • coordProj 1) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 / 2)
        ((x 0) • coordProj 0) x := by
      have hp := ((coordProj 0).hasFDerivAt (x := x)).mul ((coordProj 0).hasFDerivAt (x := x))
      have hd := hp.const_mul (1 / 2 : ℝ)
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 / 2) =
          fun y ↦ (1 / 2 : ℝ) * (coordProj 0 y * coordProj 0 y) := by
        ext y
        simp [coordProj_apply, sq]
        ring
      rw [hfn]
      convert hd using 1
      ext v
      simp [coordProj_apply, smul_eq_mul]
      ring
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2 / 2)
        ((x 1) • coordProj 1) x := by
      have hp := ((coordProj 1).hasFDerivAt (x := x)).mul ((coordProj 1).hasFDerivAt (x := x))
      have hd := hp.const_mul (1 / 2 : ℝ)
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2 / 2) =
          fun y ↦ (1 / 2 : ℝ) * (coordProj 1 y * coordProj 1 y) := by
        ext y
        simp [coordProj_apply, sq]
        ring
      rw [hfn]
      convert hd using 1
      ext v
      simp [coordProj_apply, smul_eq_mul]
      ring
    have hsub : saddlePotential = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (y 0) ^ 2 / 2 - (y 1) ^ 2 / 2 := saddlePotential_def
    rw [hsub]
    exact h0.sub h1
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hfd using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply, smul_eq_mul,
    coordProj_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [saddleGradMap_apply]
  ring

private lemma norm_saddleGradMap (x : EuclideanSpace ℝ (Fin 2)) :
    ‖saddleGradMap x‖ = ‖x‖ := by
  have hsq : ‖saddleGradMap x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      saddleGradMap_apply, Fin.isValue]
    norm_num
  nlinarith [norm_nonneg (saddleGradMap x), norm_nonneg x]

private lemma saddleGradMap_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    saddleGradMap (saddleGradMap x) = x := by
  ext i
  fin_cases i <;> simp [saddleGradMap_apply]

/-- The Monge–Ampère determinant of `saddlePotential` is identically `-1`. -/
@[simp]
theorem mongeAmpereDet_saddlePotential (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet saddlePotential x = -1 := by
  have hgrad : gradient saddlePotential = saddleGradMap :=
    funext fun y ↦ (gradient_saddlePotential y).trans (saddleGradMap_eq_toLp y).symm
  have hdiff : DifferentiableAt ℝ saddleGradMap x := saddleGradMap.differentiableAt
  rw [← det_jacobianMatrix2_gradient (hgrad.symm ▸ hdiff), hgrad]
  have hmat : jacobianMatrix2 saddleGradMap x = !![1, 0; 0, -1] := by
    ext i j
    rw [jacobianMatrix2_apply_of_differentiableAt hdiff, saddleGradMap.hasFDerivAt.fderiv]
    fin_cases i <;> fin_cases j <;>
      simp [saddleGradMap_apply]
  rw [hmat, Matrix.det_fin_two]
  norm_num

/-- Non-vacuity witness: `saddlePotential` satisfies `IsHyperbolicMASolution` on the unit ball
`Metric.ball 0 1` with target `Metric.ball 0 1` and constant right-hand side `1`. -/
theorem isHyperbolicMASolution_saddlePotential :
    IsHyperbolicMASolution (Metric.ball 0 1) (Metric.ball 0 1) (fun _ _ ↦ 1) saddlePotential := by
  rw [isHyperbolicMASolution_iff]
  refine ⟨Metric.isOpen_ball, Metric.isConnected_ball zero_lt_one,
    Metric.isOpen_ball, Metric.isConnected_ball zero_lt_one,
    (contDiff_saddlePotential.of_le le_top).contDiffOn,
    fun _ _ ↦ (contDiff_saddlePotential.of_le le_top).contDiffAt,
    fun _ _ ↦ one_ne_zero,
    fun x _ ↦ by rw [mongeAmpereDet_saddlePotential]; norm_num, ?_⟩
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
  ext y
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [gradient_saddlePotential, ← saddleGradMap_eq_toLp, norm_saddleGradMap, hx]
  · intro hy
    refine ⟨saddleGradMap y, ?_, ?_⟩
    · rw [norm_saddleGradMap, hy]
    · rw [gradient_saddlePotential, ← saddleGradMap_eq_toLp, saddleGradMap_involutive]

/-- Non-vacuity witness for the first-order system: `gradient saddlePotential` satisfies
`IsFirstOrderHyperbolicMASystem` on the unit ball `Metric.ball 0 1`. -/
theorem isFirstOrderHyperbolicMASystem_gradient_saddlePotential :
    IsFirstOrderHyperbolicMASystem (Metric.ball 0 1) (Metric.ball 0 1)
      (fun _ _ ↦ 1) (gradient saddlePotential) :=
  isFirstOrderHyperbolicMASystem_gradient_of_isHyperbolicMASolution
    isHyperbolicMASolution_saddlePotential

end SaddleWitness

end Papers.arxiv_2303_15459
