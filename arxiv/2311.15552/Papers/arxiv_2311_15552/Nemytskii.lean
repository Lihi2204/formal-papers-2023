module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Role of partial functionals
   in the study of variational systems", arXiv:2311.15552 (v1),
   https://arxiv.org/abs/2311.15552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Krasnoselskii–Nemytskii Potential Functionals and Superposition Gradients on `L²`

This module develops, under standard Lean axioms, the unified `C¹` Krasnoselskii–Nemytskii
integral functional and superposition gradient theory on `Lp E 2 μ × Lp E 2 μ` for any finite
measure space `(α, μ)` and any complete real Hilbert space `E` (specializing with zero extra
growth hypotheses both to `E = ℝ` in Subsection 3.1 and to `E = EuclideanSpace ℝ (Fin N)` in
Subsection 3.2). It also proves that a quadratic bound on a `C¹` potential `F : E × E → ℝ`
combined with one-sided diagonal monotonicity of its partial gradients automatically forces linear
growth of both partial gradients.

## Main declarations

* Pointwise partial gradients and automatic linear growth:
  * `potentialGrad₁`, `potentialGrad₁_def`, `inner_potentialGrad₁`, `inner_potentialGrad₁_right`,
    `continuous_potentialGrad₁`, `potentialGrad₁_real_eq_deriv`.
  * `potentialGrad₂`, `potentialGrad₂_def`, `inner_potentialGrad₂`, `inner_potentialGrad₂_right`,
    `continuous_potentialGrad₂`, `potentialGrad₂_real_eq_deriv`.
  * `abs_le_quad_of_two_sided_bound`, `exists_linear_bound_potentialGrad_of_quad_and_monotone`,
    `exists_quad_bound_of_linear_grad_bound`.
* `L²` Nemytskii functional, superposition gradients, Krasnoselskii continuity, and `C¹` calculus:
  * `integrable_comp_lp2_of_quad`, `integrable_comp_lp2`, `nemytskiiFunctional`,
    `nemytskiiFunctional_def`, `nemytskiiFunctional_apply`.
  * `memLp_potentialGrad₁_comp_lp2`, `memLp_potentialGrad₂_comp_lp2`,
    `nemytskiiGrad₁`, `nemytskiiGrad₁_def`, `coeFn_nemytskiiGrad₁`, `inner_nemytskiiGrad₁`,
    `nemytskiiGrad₂`, `nemytskiiGrad₂_def`, `coeFn_nemytskiiGrad₂`, `inner_nemytskiiGrad₂`.
  * `continuous_nemytskiiGrad₁`, `continuous_nemytskiiGrad₂`.
  * `nemytskiiFDerivCLM`, `nemytskiiFDerivCLM_def`, `nemytskiiFDerivCLM_apply`,
    `continuous_nemytskiiFDerivCLM`, `hasFDerivAt_nemytskiiFunctional`,
    `fderiv_nemytskiiFunctional`, `contDiff_one_nemytskiiFunctional`.
  * `inner_nemytskiiGrad₁_sub_le`, `inner_nemytskiiGrad₂_sub_ge`.
  * `piLp2LpEquivLpEuclidean`, `piLp2LpEquivLpEuclidean_coeFn`,
    `piLp2LpEquivLpEuclidean_symm_coeFn`.

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`):

* Section 3, Subsection 3.1 (Nemytskii integral functional `N(u, v) = ∫_Ω F(u, v)`, partial
  superposition operators `f₁ = F_u`, `f₂ = F_v`, growth condition `(H1)`, and monotonicity
  condition `(H2)`, lines 640–670 & 697–726): `potentialGrad₁`, `potentialGrad₂`,
  `abs_le_quad_of_two_sided_bound`, `exists_linear_bound_potentialGrad_of_quad_and_monotone`,
  `exists_quad_bound_of_linear_grad_bound`, `integrable_comp_lp2`, `nemytskiiFunctional`,
  `nemytskiiGrad₁`, `nemytskiiGrad₂`, `continuous_nemytskiiGrad₁`, `continuous_nemytskiiGrad₂`,
  `hasFDerivAt_nemytskiiFunctional`, `contDiff_one_nemytskiiFunctional`,
  `inner_nemytskiiGrad₁_sub_le`, `inner_nemytskiiGrad₂_sub_ge`.
* Section 3, Subsection 3.2 (vector-valued Nemytskii functional `N(u₁, u₂) = ∫_{Ω'} F(u₁, u₂)` on
  `(ℝ^N)²` and `L²(Ω'; ℝ^N)`, lines 749 & 760–764): unified real Hilbert space formulation
  bridged to componentwise `PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ)` via `piLp2LpEquivLpEuclidean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15552

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Pointwise Partial Gradients and Automatic Linear Growth -/

section QuadBoundHelper

/-- Two-sided asymmetric quadratic bounds (in either variable ordering) imply the unified
quadratic modulus bound `|F (x, y)| ≤ max (max τ₁ τ₂) C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)`. -/
theorem abs_le_quad_of_two_sided_bound {E : Type*} [SeminormedAddCommGroup E]
    {F : E × E → ℝ} {τ₁ τ₂ C : ℝ} (hC : 0 ≤ C)
    (h : (∀ x y : E, -τ₁ * ‖y‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖x‖ ^ 2 + C) ∨
      (∀ x y : E, -τ₁ * ‖x‖ ^ 2 - C ≤ F (x, y) ∧ F (x, y) ≤ τ₂ * ‖y‖ ^ 2 + C))
    (x y : E) :
    |F (x, y)| ≤ max (max τ₁ τ₂) C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  set K : ℝ := max (max τ₁ τ₂) C
  have hK₁ : τ₁ ≤ K := (le_max_left τ₁ τ₂).trans (le_max_left _ C)
  have hK₂ : τ₂ ≤ K := (le_max_right τ₁ τ₂).trans (le_max_left _ C)
  have hKC : C ≤ K := le_max_right _ C
  have hK0 : 0 ≤ K := hC.trans hKC
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hy2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg ‖y‖
  rcases h with h1 | h2
  · obtain ⟨hlo, hhi⟩ := h1 x y
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hτy : τ₁ * ‖y‖ ^ 2 ≤ K * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hK₁ hy2
      have hKx : 0 ≤ K * ‖x‖ ^ 2 := mul_nonneg hK0 hx2
      linarith
    · have hτx : τ₂ * ‖x‖ ^ 2 ≤ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hK₂ hx2
      have hKy : 0 ≤ K * ‖y‖ ^ 2 := mul_nonneg hK0 hy2
      linarith
  · obtain ⟨hlo, hhi⟩ := h2 x y
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hτx : τ₁ * ‖x‖ ^ 2 ≤ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hK₁ hx2
      have hKy : 0 ≤ K * ‖y‖ ^ 2 := mul_nonneg hK0 hy2
      linarith
    · have hτy : τ₂ * ‖y‖ ^ 2 ≤ K * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hK₂ hy2
      have hKx : 0 ≤ K * ‖x‖ ^ 2 := mul_nonneg hK0 hx2
      linarith

end QuadBoundHelper

section PointwiseGradients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Riesz partial gradient of `F : E × E → ℝ` with respect to the first variable at `(x, y)`. -/
def potentialGrad₁ (F : E × E → ℝ) (x y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ E E))

/-- Definitional unfolding of `potentialGrad₁`. -/
theorem potentialGrad₁_def (F : E × E → ℝ) (x y : E) :
    potentialGrad₁ F x y =
      (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) := by
  rfl

/-- Riesz partial gradient of `F : E × E → ℝ` with respect to the second variable at `(x, y)`. -/
def potentialGrad₂ (F : E × E → ℝ) (x y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ E E))

/-- Definitional unfolding of `potentialGrad₂`. -/
theorem potentialGrad₂_def (F : E × E → ℝ) (x y : E) :
    potentialGrad₂ F x y =
      (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) := by
  rfl

/-- Inner-product characterization `⟪potentialGrad₁ F x y, w⟫_ℝ = fderiv ℝ F (x, y) (w, 0)`. -/
@[simp, grind =]
theorem inner_potentialGrad₁ (F : E × E → ℝ) (x y w : E) :
    ⟪potentialGrad₁ F x y, w⟫_ℝ = fderiv ℝ F (x, y) (w, 0) := by
  rw [potentialGrad₁_def, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Symmetric inner-product characterization `⟪w, potentialGrad₁ F x y⟫_ℝ = DF(x, y)(w, 0)`. -/
theorem inner_potentialGrad₁_right (F : E × E → ℝ) (x y w : E) :
    ⟪w, potentialGrad₁ F x y⟫_ℝ = fderiv ℝ F (x, y) (w, 0) := by
  rw [real_inner_comm, inner_potentialGrad₁]

/-- Inner-product characterization `⟪potentialGrad₂ F x y, w⟫_ℝ = fderiv ℝ F (x, y) (0, w)`. -/
@[simp, grind =]
theorem inner_potentialGrad₂ (F : E × E → ℝ) (x y w : E) :
    ⟪potentialGrad₂ F x y, w⟫_ℝ = fderiv ℝ F (x, y) (0, w) := by
  rw [potentialGrad₂_def, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Symmetric inner-product characterization `⟪w, potentialGrad₂ F x y⟫_ℝ = DF(x, y)(0, w)`. -/
theorem inner_potentialGrad₂_right (F : E × E → ℝ) (x y w : E) :
    ⟪w, potentialGrad₂ F x y⟫_ℝ = fderiv ℝ F (x, y) (0, w) := by
  rw [real_inner_comm, inner_potentialGrad₂]

/-- Decomposition `fderiv ℝ F (x, y) (w₁, w₂) = ⟪potentialGrad₁, w₁⟫ + ⟪potentialGrad₂, w₂⟫`. -/
theorem fderiv_pair_eq_inner_potentialGrad (F : E × E → ℝ) (x y w₁ w₂ : E) :
    fderiv ℝ F (x, y) (w₁, w₂) =
      ⟪potentialGrad₁ F x y, w₁⟫_ℝ + ⟪potentialGrad₂ F x y, w₂⟫_ℝ := by
  rw [inner_potentialGrad₁, inner_potentialGrad₂, ← map_add]
  congr 1
  ext <;> simp

/-- For fixed `y`, `x ↦ F (x, y)` has Fréchet derivative `⟪potentialGrad₁ F x y, ·⟫_ℝ`. -/
theorem hasFDerivAt_slice_fst {F : E × E → ℝ} {x y : E} (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun x' ↦ F (x', y)) (InnerProductSpace.toDual ℝ E (potentialGrad₁ F x y)) x := by
  have hcomp := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  rwa [potentialGrad₁_def, LinearIsometryEquiv.apply_symm_apply]

/-- For fixed `x`, `y ↦ F (x, y)` has Fréchet derivative `⟪potentialGrad₂ F x y, ·⟫_ℝ`. -/
theorem hasFDerivAt_slice_snd {F : E × E → ℝ} {x y : E} (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun y' ↦ F (x, y')) (InnerProductSpace.toDual ℝ E (potentialGrad₂ F x y)) y := by
  have hcomp := hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  rwa [potentialGrad₂_def, LinearIsometryEquiv.apply_symm_apply]

/-- Joint continuity of `(x, y) ↦ potentialGrad₁ F x y` when `F` is `C¹`. -/
theorem continuous_potentialGrad₁ {F : E × E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : E × E ↦ potentialGrad₁ F p.1 p.2) := by
  have hfderiv : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hfderiv.clm_comp continuous_const)

/-- Joint continuity of `(x, y) ↦ potentialGrad₂ F x y` when `F` is `C¹`. -/
theorem continuous_potentialGrad₂ {F : E × E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : E × E ↦ potentialGrad₂ F p.1 p.2) := by
  have hfderiv : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hfderiv.clm_comp continuous_const)

/-- One-variable convex-perturbation gradient bound: if `g : E → ℝ` has gradient `∇g` with
monotone increments `⟪∇g z - ∇g z', z - z'⟫_ℝ ≥ 0` everywhere, then for every `x : E` and
`R > 0` there exists a unit-ball displacement `w` (`‖w‖ ≤ 1`) such that
`R * ‖∇g x‖ ≤ g (x + R • w) - g x`. -/
private lemma exists_unit_disp_mul_norm_grad_le_sub {g : E → ℝ} {gradG : E → E}
    (hg : ∀ z : E, HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradG z)) z)
    (hmono : ∀ z z' : E, 0 ≤ ⟪gradG z - gradG z', z - z'⟫_ℝ)
    (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ w : E, ‖w‖ ≤ 1 ∧ R * ‖gradG x‖ ≤ g (x + R • w) - g x := by
  by_cases hv : gradG x = 0
  · exact ⟨0, by simp, by simp [hv]⟩
  · have hv_pos : 0 < ‖gradG x‖ := norm_pos_iff.mpr hv
    let w : E := ‖gradG x‖⁻¹ • gradG x
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    let ψ : ℝ → ℝ := fun t ↦ g (x + t • w) - t * ⟪gradG x, w⟫_ℝ
    have hψ_deriv : ∀ t : ℝ,
        HasDerivAt ψ (⟪gradG (x + t • w) - gradG x, w⟫_ℝ) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
        have h1 := ((hasDerivAt_id t).smul_const w).const_add x
        simpa only [id_eq, one_smul] using h1
      have hg_t : HasDerivAt (fun s : ℝ ↦ g (x + s • w)) ⟪gradG (x + t • w), w⟫_ℝ t := by
        have h2 := (hg (x + t • w)).comp_hasDerivAt t hlin
        exact h2
      have h3 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradG x, w⟫_ℝ) ⟪gradG x, w⟫_ℝ t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradG x, w⟫_ℝ
      have hsub := hg_t.sub h3
      rwa [← inner_sub_left] at hsub
    have hψ_mono : MonotoneOn ψ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hψ_deriv t).deriv]
      have ht_pos : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
      have hm := hmono (x + t • w) x
      rw [add_sub_cancel_left, inner_smul_right] at hm
      exact nonneg_of_mul_nonneg_right hm ht_pos
    have hle : ψ 0 ≤ ψ R := hψ_mono (le_refl (0 : ℝ)) hR.le hR.le
    have hvw : ⟪gradG x, w⟫_ℝ = ‖gradG x‖ := by
      dsimp only [w]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul]
    dsimp only [ψ] at hle
    rw [zero_smul, add_zero, zero_mul, sub_zero, hvw] at hle
    exact ⟨w, hw_norm.le, by linarith⟩

/-- **Automatic linear gradient growth from quadratic potential + one-sided monotonicity.**
If `F : E × E → ℝ` is `C¹`, satisfies the quadratic bound
`|F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)`, and its partial gradients satisfy the one-sided
diagonal monotonicity bounds
`⟪potentialGrad₁ F x y - potentialGrad₁ F x' y, x - x'⟫_ℝ ≤ m₁₁ * ‖x - x'‖ ^ 2` and
`-(m₂₂ * ‖y - y'‖ ^ 2) ≤ ⟪potentialGrad₂ F x y - potentialGrad₂ F x y', y - y'⟫_ℝ`,
then there exists `L > 0` such that both `‖potentialGrad₁ F x y‖` and `‖potentialGrad₂ F x y‖`
are bounded by `L * (1 + ‖x‖ + ‖y‖)` for all `x, y : E`. -/
theorem exists_linear_bound_potentialGrad_of_quad_and_monotone {F : E × E → ℝ}
    (hF : ContDiff ℝ 1 F) {K m₁₁ m₂₂ : ℝ} (hK : 0 ≤ K) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (hquad : ∀ x y : E, |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (hmono₁ : ∀ x x' y : E,
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y, x - x'⟫_ℝ ≤ m₁₁ * ‖x - x'‖ ^ 2)
    (hmono₂ : ∀ x y y' : E,
      -(m₂₂ * ‖y - y'‖ ^ 2) ≤ ⟪potentialGrad₂ F x y - potentialGrad₂ F x y', y - y'⟫_ℝ) :
    ∃ L > 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  set m : ℝ := max m₁₁ m₂₂
  have hm₁ : m₁₁ ≤ m := le_max_left _ _
  have hm₂ : m₂₂ ≤ m := le_max_right _ _
  set L : ℝ := 3 * m + 9 * K + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨L, hL_pos, fun x y ↦ ?_⟩
  set R : ℝ := 1 + ‖x‖ + ‖y‖
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hR_pos : 0 < R := by positivity
  have hx_le_R : ‖x‖ ≤ R := by dsimp only [R]; linarith
  have hy_le_R : ‖y‖ ≤ R := by dsimp only [R]; linarith
  have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx0 hx_le_R 2
  have hy_sq : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hy0 hy_le_R 2
  have h1_sq : (1 : ℝ) ≤ R ^ 2 := by
    have : 1 ≤ R := by dsimp only [R]; linarith
    nlinarith
  have hF_xy : |F (x, y)| ≤ 3 * K * R ^ 2 := by
    calc |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := hquad x y
      _ ≤ K * (R ^ 2 + R ^ 2 + R ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 3 * K * R ^ 2 := by ring
  have hnsq_fderiv : ∀ (c : ℝ) (z : E),
      HasFDerivAt (fun z' : E ↦ (1 / 2 : ℝ) * c * ‖z'‖ ^ 2)
        (InnerProductSpace.toDual ℝ E (c • z)) z := fun c z ↦ by
    have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul ((1 / 2 : ℝ) * c)
    refine h1.congr_fderiv ?_
    ext u
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  constructor
  · -- First partial gradient via g(z) = (1/2) * m₁₁ * ‖z‖² - F(z, y)
    let g : E → ℝ := fun z ↦ (1 / 2 : ℝ) * m₁₁ * ‖z‖ ^ 2 - F (z, y)
    let gradG : E → E := fun z ↦ m₁₁ • z - potentialGrad₁ F z y
    have hg_deriv : ∀ z : E, HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradG z)) z := fun z ↦ by
      have hsub := (hnsq_fderiv m₁₁ z).fun_sub (hasFDerivAt_slice_fst (hdiff (z, y)))
      rwa [← map_sub] at hsub
    have hg_mono : ∀ z z' : E, 0 ≤ ⟪gradG z - gradG z', z - z'⟫_ℝ := fun z z' ↦ by
      have heq : gradG z - gradG z' =
          m₁₁ • (z - z') - (potentialGrad₁ F z y - potentialGrad₁ F z' y) := by
        dsimp only [gradG]; rw [smul_sub]; abel
      rw [heq, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      linarith [hmono₁ z z' y]
    obtain ⟨w, hw_le, hw_est⟩ := exists_unit_disp_mul_norm_grad_le_sub hg_deriv hg_mono x hR_pos
    have hnorm_xRw : ‖x + R • w‖ ≤ 2 * R := by
      calc ‖x + R • w‖ ≤ ‖x‖ + ‖R • w‖ := norm_add_le _ _
        _ = ‖x‖ + R * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
        _ ≤ R + R * 1 := add_le_add hx_le_R (mul_le_mul_of_nonneg_left hw_le hR_pos.le)
        _ = 2 * R := by ring
    have hnorm_xRw_sq : ‖x + R • w‖ ^ 2 ≤ 4 * R ^ 2 := by
      calc ‖x + R • w‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_xRw 2
        _ = 4 * R ^ 2 := by ring
    have hF_xRw : |F (x + R • w, y)| ≤ 6 * K * R ^ 2 := by
      calc |F (x + R • w, y)| ≤ K * (1 + ‖x + R • w‖ ^ 2 + ‖y‖ ^ 2) := hquad (x + R • w) y
        _ ≤ K * (R ^ 2 + 4 * R ^ 2 + R ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 6 * K * R ^ 2 := by ring
    have hg_diff : g (x + R • w) - g x ≤ (2 * m₁₁ + 9 * K) * R ^ 2 := by
      dsimp only [g]
      have h1 : (1 / 2 : ℝ) * m₁₁ * ‖x + R • w‖ ^ 2 ≤ 2 * m₁₁ * R ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_xRw_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * m₁₁)
        linarith
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * m₁₁ * ‖x‖ ^ 2 := by positivity
      have h3 : -F (x + R • w, y) ≤ 6 * K * R ^ 2 := (neg_le_abs _).trans hF_xRw
      have h4 : F (x, y) ≤ 3 * K * R ^ 2 := (le_abs_self _).trans hF_xy
      linarith
    have hv_le : ‖gradG x‖ ≤ (2 * m₁₁ + 9 * K) * R := by
      have hmul : R * ‖gradG x‖ ≤ R * ((2 * m₁₁ + 9 * K) * R) := by
        calc R * ‖gradG x‖ ≤ g (x + R • w) - g x := hw_est
          _ ≤ (2 * m₁₁ + 9 * K) * R ^ 2 := hg_diff
          _ = R * ((2 * m₁₁ + 9 * K) * R) := by ring
      exact le_of_mul_le_mul_left hmul hR_pos
    have hgrad_le : ‖potentialGrad₁ F x y‖ ≤ ‖m₁₁ • x‖ + ‖gradG x‖ := by
      have heq : potentialGrad₁ F x y = m₁₁ • x - gradG x := by dsimp only [gradG]; abel
      rw [heq]; exact norm_sub_le _ _
    have hmx_le : ‖m₁₁ • x‖ ≤ m₁₁ * R := by
      rw [norm_smul, Real.norm_of_nonneg hm₁₁]
      exact mul_le_mul_of_nonneg_left hx_le_R hm₁₁
    have hcoef : 3 * m₁₁ + 9 * K ≤ L := by dsimp only [L]; linarith
    calc ‖potentialGrad₁ F x y‖ ≤ m₁₁ * R + (2 * m₁₁ + 9 * K) * R :=
          hgrad_le.trans (add_le_add hmx_le hv_le)
      _ = (3 * m₁₁ + 9 * K) * R := by ring
      _ ≤ L * R := mul_le_mul_of_nonneg_right hcoef hR_pos.le
  · -- Second partial gradient via h(z) = (1/2) * m₂₂ * ‖z‖² + F(x, z)
    let h : E → ℝ := fun z ↦ (1 / 2 : ℝ) * m₂₂ * ‖z‖ ^ 2 + F (x, z)
    let gradH : E → E := fun z ↦ m₂₂ • z + potentialGrad₂ F x z
    have hh_deriv : ∀ z : E, HasFDerivAt h (InnerProductSpace.toDual ℝ E (gradH z)) z := fun z ↦ by
      have hadd := (hnsq_fderiv m₂₂ z).fun_add (hasFDerivAt_slice_snd (hdiff (x, z)))
      rwa [← map_add] at hadd
    have hh_mono : ∀ z z' : E, 0 ≤ ⟪gradH z - gradH z', z - z'⟫_ℝ := fun z z' ↦ by
      have heq : gradH z - gradH z' =
          m₂₂ • (z - z') + (potentialGrad₂ F x z - potentialGrad₂ F x z') := by
        dsimp only [gradH]; rw [smul_sub]; abel
      rw [heq, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      linarith [hmono₂ x z z']
    obtain ⟨w, hw_le, hw_est⟩ := exists_unit_disp_mul_norm_grad_le_sub hh_deriv hh_mono y hR_pos
    have hnorm_yRw : ‖y + R • w‖ ≤ 2 * R := by
      calc ‖y + R • w‖ ≤ ‖y‖ + ‖R • w‖ := norm_add_le _ _
        _ = ‖y‖ + R * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
        _ ≤ R + R * 1 := add_le_add hy_le_R (mul_le_mul_of_nonneg_left hw_le hR_pos.le)
        _ = 2 * R := by ring
    have hnorm_yRw_sq : ‖y + R • w‖ ^ 2 ≤ 4 * R ^ 2 := by
      calc ‖y + R • w‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_yRw 2
        _ = 4 * R ^ 2 := by ring
    have hF_yRw : |F (x, y + R • w)| ≤ 6 * K * R ^ 2 := by
      calc |F (x, y + R • w)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y + R • w‖ ^ 2) := hquad x (y + R • w)
        _ ≤ K * (R ^ 2 + R ^ 2 + 4 * R ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = 6 * K * R ^ 2 := by ring
    have hh_diff : h (y + R • w) - h y ≤ (2 * m₂₂ + 9 * K) * R ^ 2 := by
      dsimp only [h]
      have h1 : (1 / 2 : ℝ) * m₂₂ * ‖y + R • w‖ ^ 2 ≤ 2 * m₂₂ * R ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_yRw_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * m₂₂)
        linarith
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * m₂₂ * ‖y‖ ^ 2 := by positivity
      have h3 : F (x, y + R • w) ≤ 6 * K * R ^ 2 := (le_abs_self _).trans hF_yRw
      have h4 : -F (x, y) ≤ 3 * K * R ^ 2 := (neg_le_abs _).trans hF_xy
      linarith
    have hv_le : ‖gradH y‖ ≤ (2 * m₂₂ + 9 * K) * R := by
      have hmul : R * ‖gradH y‖ ≤ R * ((2 * m₂₂ + 9 * K) * R) := by
        calc R * ‖gradH y‖ ≤ h (y + R • w) - h y := hw_est
          _ ≤ (2 * m₂₂ + 9 * K) * R ^ 2 := hh_diff
          _ = R * ((2 * m₂₂ + 9 * K) * R) := by ring
      exact le_of_mul_le_mul_left hmul hR_pos
    have hgrad_le : ‖potentialGrad₂ F x y‖ ≤ ‖gradH y‖ + ‖m₂₂ • y‖ := by
      have heq : potentialGrad₂ F x y = gradH y - m₂₂ • y := by dsimp only [gradH]; abel
      rw [heq]; exact norm_sub_le _ _
    have hmy_le : ‖m₂₂ • y‖ ≤ m₂₂ * R := by
      rw [norm_smul, Real.norm_of_nonneg hm₂₂]
      exact mul_le_mul_of_nonneg_left hy_le_R hm₂₂
    have hcoef : 3 * m₂₂ + 9 * K ≤ L := by dsimp only [L]; linarith
    calc ‖potentialGrad₂ F x y‖ ≤ (2 * m₂₂ + 9 * K) * R + m₂₂ * R :=
          hgrad_le.trans (add_le_add hv_le hmy_le)
      _ = (3 * m₂₂ + 9 * K) * R := by ring
      _ ≤ L * R := mul_le_mul_of_nonneg_right hcoef hR_pos.le

/-- Quadratic potential growth deduced from linear growth of `potentialGrad₁` and `potentialGrad₂`:
if `F` is `C¹` and `‖potentialGrad₁ F x y‖, ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)`,
then there exists `K ≥ 0` such that `|F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)` for all `x, y`. -/
theorem exists_quad_bound_of_linear_grad_bound {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    ∃ K ≥ 0, ∀ x y : E, |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  set K : ℝ := |F (0, 0)| + 3 * L
  refine ⟨K, by positivity, fun x y ↦ ?_⟩
  let γ : ℝ → E × E := fun t ↦ (t • x, t • y)
  let φ : ℝ → ℝ := fun t ↦ F (γ t)
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ
        (⟪potentialGrad₁ F (t • x) (t • y), x⟫_ℝ +
          ⟪potentialGrad₂ F (t • x) (t • y), y⟫_ℝ) t := fun t ↦ by
    have hγ : HasDerivAt γ (x, y) t := by
      have hx : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
      have hy : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const y
      exact hx.prodMk hy
    have hcomp := (hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    rwa [fderiv_pair_eq_inner_potentialGrad] at hcomp
  set M : ℝ := L * (1 + ‖x‖ + ‖y‖) * (‖x‖ + ‖y‖)
  have hM0 : 0 ≤ M := by positivity
  have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ M := fun t ht ↦ by
    rw [(hφ_deriv t).deriv, Real.norm_eq_abs]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have htx : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg x) ht1
    have hty : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg y) ht1
    obtain ⟨hg1, hg2⟩ := hgrad (t • x) (t • y)
    have hR : 1 + ‖t • x‖ + ‖t • y‖ ≤ 1 + ‖x‖ + ‖y‖ := by linarith
    have hb1 : ‖potentialGrad₁ F (t • x) (t • y)‖ ≤ L * (1 + ‖x‖ + ‖y‖) :=
      hg1.trans (mul_le_mul_of_nonneg_left hR hL)
    have hb2 : ‖potentialGrad₂ F (t • x) (t • y)‖ ≤ L * (1 + ‖x‖ + ‖y‖) :=
      hg2.trans (mul_le_mul_of_nonneg_left hR hL)
    calc |⟪potentialGrad₁ F (t • x) (t • y), x⟫_ℝ + ⟪potentialGrad₂ F (t • x) (t • y), y⟫_ℝ|
        ≤ |⟪potentialGrad₁ F (t • x) (t • y), x⟫_ℝ| +
            |⟪potentialGrad₂ F (t • x) (t • y), y⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖potentialGrad₁ F (t • x) (t • y)‖ * ‖x‖ +
            ‖potentialGrad₂ F (t • x) (t • y)‖ * ‖y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ L * (1 + ‖x‖ + ‖y‖) * ‖x‖ + L * (1 + ‖x‖ + ‖y‖) * ‖y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hb1 (norm_nonneg x))
            (mul_le_mul_of_nonneg_right hb2 (norm_nonneg y))
      _ = M := by dsimp only [M]; ring
  have hsub_le : ‖φ 1 - φ 0‖ ≤ M * ‖(1 : ℝ) - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hφ_deriv t).differentiableAt) hderiv_le
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hdiff_F : |F (x, y) - F (0, 0)| ≤ M := by
    simpa only [φ, γ, one_smul, zero_smul, sub_zero, Real.norm_eq_abs, abs_one, mul_one]
      using hsub_le
  have hM_quad : M ≤ 3 * L * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hsq : (1 + ‖x‖ + ‖y‖) * (‖x‖ + ‖y‖) ≤ 3 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
      have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖y‖ - 1), sq_nonneg (‖x‖ - ‖y‖)]
    calc M = L * ((1 + ‖x‖ + ‖y‖) * (‖x‖ + ‖y‖)) := by dsimp only [M]; ring
      _ ≤ L * (3 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left hsq hL
      _ = 3 * L * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
  have hF0_quad : |F (0, 0)| ≤ |F (0, 0)| * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have : 1 ≤ 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    exact le_mul_of_one_le_right (abs_nonneg _) this
  calc |F (x, y)| = |(F (x, y) - F (0, 0)) + F (0, 0)| := by ring_nf
    _ ≤ |F (x, y) - F (0, 0)| + |F (0, 0)| := abs_add_le _ _
    _ ≤ 3 * L * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) + |F (0, 0)| * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
        add_le_add (hdiff_F.trans hM_quad) hF0_quad
    _ = K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by dsimp only [K]; ring

end PointwiseGradients

section RealGradients

/-- Scalar specialization (`E = ℝ`): `potentialGrad₁ F x y = deriv (fun t ↦ F (t, y)) x`. -/
theorem potentialGrad₁_real_eq_deriv {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    potentialGrad₁ F x y = deriv (fun t ↦ F (t, y)) x := by
  have hd := (hasFDerivAt_slice_fst (hF (x, y))).hasDerivAt
  have heq := hd.deriv.symm
  rwa [InnerProductSpace.toDual_apply_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, one_mul, RCLike.re_to_real] at heq

/-- Scalar specialization (`E = ℝ`): `potentialGrad₂ F x y = deriv (fun t ↦ F (x, t)) y`. -/
theorem potentialGrad₂_real_eq_deriv {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    potentialGrad₂ F x y = deriv (fun t ↦ F (x, t)) y := by
  have hd := (hasFDerivAt_slice_snd (hF (x, y))).hasDerivAt
  have heq := hd.deriv.symm
  rwa [InnerProductSpace.toDual_apply_apply, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, one_mul, RCLike.re_to_real] at heq

end RealGradients

/-! ### 2. Krasnoselskii Continuity and `C¹` Differentiability on `Lp E 2 μ × Lp E 2 μ` -/

section NemytskiiBasic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E]

/-- Integrability of `z ↦ F (u z, v z)` for `u, v ∈ L²(μ; E)` on a finite measure space whenever
`F` is continuous and satisfies a quadratic bound. -/
theorem integrable_comp_lp2_of_quad [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : Continuous F)
    {K : ℝ} (hquad : ∀ x y : E, |F (x, y)| ≤ K * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (u v : Lp E 2 μ) :
    Integrable (fun z ↦ F (u z, v z)) μ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ F (u z, v z)) μ :=
    hF.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v))
  have hint_dom : Integrable (fun z ↦ K * (1 + ‖u z‖ ^ 2 + ‖v z‖ ^ 2)) μ :=
    (((integrable_const (1 : ℝ)).add (Lp.memLp u).norm.integrable_sq).add
      (Lp.memLp v).norm.integrable_sq).const_mul K
  refine hint_dom.mono' hmeas (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hquad (u z) (v z)

/-- Krasnoselskii–Nemytskii integral functional `(u, v) ↦ ∫ z, F (u z, v z) ∂μ` on
`Lp E 2 μ × Lp E 2 μ`. -/
def nemytskiiFunctional (μ : Measure α) (F : E × E → ℝ) (p : Lp E 2 μ × Lp E 2 μ) : ℝ :=
  ∫ z, F (p.1 z, p.2 z) ∂μ

/-- Definitional unfolding of `nemytskiiFunctional`. -/
theorem nemytskiiFunctional_def (μ : Measure α) (F : E × E → ℝ) (p : Lp E 2 μ × Lp E 2 μ) :
    nemytskiiFunctional μ F p = ∫ z, F (p.1 z, p.2 z) ∂μ := by
  rfl

/-- Evaluation of `nemytskiiFunctional` on a pair `(u, v)`. -/
@[simp, grind =]
theorem nemytskiiFunctional_apply (μ : Measure α) (F : E × E → ℝ) (u v : Lp E 2 μ) :
    nemytskiiFunctional μ F (u, v) = ∫ z, F (u z, v z) ∂μ := by
  rfl

/-- Helper: any continuous map `g : E × E → E` with linear growth
`‖g (x, y)‖ ≤ L * (1 + ‖x‖ + ‖y‖)` composes with `u, v ∈ L²(μ; E)` to yield an `L²(μ; E)`
function on a finite measure space. -/
private lemma memLp_comp_lp2_of_linear_bound [IsFiniteMeasure μ] {g : E × E → E}
    (hg : Continuous g) {L : ℝ}
    (hbound : ∀ x y : E, ‖g (x, y)‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : Lp E 2 μ) :
    MemLp (fun z ↦ g (u z, v z)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ g (u z, v z)) μ :=
    hg.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v))
  have hdom : MemLp (fun z ↦ L * (1 + ‖u z‖ + ‖v z‖)) 2 μ :=
    (((memLp_const (1 : ℝ)).add (Lp.memLp u).norm).add (Lp.memLp v).norm).const_mul L
  exact hdom.mono' hmeas (.of_forall fun z ↦ hbound (u z) (v z))

/-- Cauchy–Schwarz helper on `Lp E 2 μ`: `∫ z, ‖f z‖ * ‖g z‖ ∂μ ≤ ‖f‖ * ‖g‖`. -/
private lemma integral_norm_mul_norm_le_lp2 (f g : Lp E 2 μ) :
    ∫ z, ‖f z‖ * ‖g z‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (Lp.memLp f).norm
    (Lp.memLp g).norm
  rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq, ← mul_pow] at h
  exact (abs_le_of_sq_le_sq h (by positivity)).trans' (le_abs_self _)

/-- General Krasnoselskii continuity engine on `Lp E 2 μ × Lp E 2 μ → Lp E 2 μ` via geometric
sub-subsequence extraction and dominated convergence. -/
private lemma continuous_superposition_lp2 [CompleteSpace E] [IsFiniteMeasure μ] {g : E × E → E}
    (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y : E, ‖g (x, y)‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    Continuous (fun p : Lp E 2 μ × Lp E 2 μ ↦
      (memLp_comp_lp2_of_linear_bound hg hbound p.1 p.2).toLp
        (fun z ↦ g (p.1 z, p.2 z))) := by
  let G : Lp E 2 μ × Lp E 2 μ → Lp E 2 μ := fun p ↦
    (memLp_comp_lp2_of_linear_bound hg hbound p.1 p.2).toLp (fun z ↦ g (p.1 z, p.2 z))
  rw [continuous_iff_seqContinuous]
  intro seq p₀ hseq
  have hseq₁ : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto _).comp hseq
  have hseq₂ : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto _).comp hseq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_suff : Tendsto (fun n ↦ ‖G (seq n) - G p₀‖ ^ 2) atTop (𝓝 0) →
      Tendsto (fun n ↦ ‖G (seq n) - G p₀‖) atTop (𝓝 0) := fun hsq ↦ by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  apply hsq_suff
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsub₁ : Tendsto (fun k ↦ (seq (ns k)).1) atTop (𝓝 p₀.1) := hseq₁.comp hns
  have hsub₂ : Tendsto (fun k ↦ (seq (ns k)).2) atTop (𝓝 p₀.2) := hseq₂.comp hns
  have hev : ∀ j : ℕ, ∀ᶠ k in atTop,
      ‖(seq (ns k)).1 - p₀.1‖ ≤ ((1 : ℝ) / 2) ^ j ∧
        ‖(seq (ns k)).2 - p₀.2‖ ≤ ((1 : ℝ) / 2) ^ j := fun j ↦ by
    have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ j := by positivity
    have he₁ := (tendsto_iff_norm_sub_tendsto_zero.mp hsub₁).eventually (Iic_mem_nhds hpos)
    have he₂ := (tendsto_iff_norm_sub_tendsto_zero.mp hsub₂).eventually (Iic_mem_nhds hpos)
    filter_upwards [he₁, he₂] with k hk₁ hk₂
    exact ⟨hk₁, hk₂⟩
  obtain ⟨ms, _, hms_est⟩ := Filter.extraction_forall_of_eventually hev
  refine ⟨ms, ?_⟩
  let u_sub : ℕ → Lp E 2 μ := fun j ↦ (seq (ns (ms j))).1
  let v_sub : ℕ → Lp E 2 μ := fun j ↦ (seq (ns (ms j))).2
  let du : ℕ → Lp E 2 μ := fun j ↦ u_sub j - p₀.1
  let dv : ℕ → Lp E 2 μ := fun j ↦ v_sub j - p₀.2
  have hsum_geom : Summable (fun j : ℕ ↦ ((1 : ℝ) / 2) ^ j) := summable_geometric_two
  have htsum_du_fin : ∑' j : ℕ, ‖du j‖ₑ ≠ ∞ := by
    have hle : ∑' j : ℕ, ‖du j‖ₑ ≤ ∑' j : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ j) :=
      tsum_le_tsum fun j ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hms_est j).1
    have heq : ∑' j : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ j) =
        ENNReal.ofReal (∑' j : ℕ, ((1 : ℝ) / 2) ^ j) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom).symm
    exact ne_of_lt (hle.trans_lt (heq ▸ ENNReal.ofReal_lt_top))
  have htsum_dv_fin : ∑' j : ℕ, ‖dv j‖ₑ ≠ ∞ := by
    have hle : ∑' j : ℕ, ‖dv j‖ₑ ≤ ∑' j : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ j) :=
      tsum_le_tsum fun j ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hms_est j).2
    have heq : ∑' j : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ j) =
        ENNReal.ofReal (∑' j : ℕ, ((1 : ℝ) / 2) ^ j) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom).symm
    exact ne_of_lt (hle.trans_lt (heq ▸ ENNReal.ofReal_lt_top))
  let du_norm : ℕ → Lp ℝ 2 μ := fun j ↦ (Lp.memLp (du j)).norm.toLp (fun z ↦ ‖du j z‖)
  let dv_norm : ℕ → Lp ℝ 2 μ := fun j ↦ (Lp.memLp (dv j)).norm.toLp (fun z ↦ ‖dv j z‖)
  have hdu_norm_eq : ∀ j, ‖du_norm j‖ = ‖du j‖ := fun j ↦ by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (du j) (Lp.aestronglyMeasurable (du j))]
  have hdv_norm_eq : ∀ j, ‖dv_norm j‖ = ‖dv j‖ := fun j ↦ by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (dv j) (Lp.aestronglyMeasurable (dv j))]
  have htsum_dun_fin : ∑' j : ℕ, ‖du_norm j‖ₑ ≠ ∞ := by
    simpa only [← ofReal_norm, hdu_norm_eq] using htsum_du_fin
  have htsum_dvn_fin : ∑' j : ℕ, ‖dv_norm j‖ₑ ≠ ∞ := by
    simpa only [← ofReal_norm, hdv_norm_eq] using htsum_dv_fin
  let U_dom : Lp ℝ 2 μ := ∑' j : ℕ, du_norm j
  let V_dom : Lp ℝ 2 μ := ∑' j : ℕ, dv_norm j
  have hU_hasSum := Lp.hasSum_coeFn_tsum htsum_dun_fin
  have hV_hasSum := Lp.hasSum_coeFn_tsum htsum_dvn_fin
  have hdu_hasSum := Lp.hasSum_coeFn_tsum htsum_du_fin
  have hdv_hasSum := Lp.hasSum_coeFn_tsum htsum_dv_fin
  have hdu_coe : ∀ᵐ z ∂μ, ∀ j : ℕ, du j z = u_sub j z - p₀.1 z :=
    ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (u_sub j) p₀.1
  have hdv_coe : ∀ᵐ z ∂μ, ∀ j : ℕ, dv j z = v_sub j z - p₀.2 z :=
    ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (v_sub j) p₀.2
  have hdun_coe : ∀ᵐ z ∂μ, ∀ j : ℕ, du_norm j z = ‖du j z‖ :=
    ae_all_iff.mpr fun j ↦ ((Lp.memLp (du j)).norm).coeFn_toLp
  have hdvn_coe : ∀ᵐ z ∂μ, ∀ j : ℕ, dv_norm j z = ‖dv j z‖ :=
    ae_all_iff.mpr fun j ↦ ((Lp.memLp (dv j)).norm).coeFn_toLp
  have hG_coe : ∀ᵐ z ∂μ, ∀ j : ℕ,
      (G (seq (ns (ms j))) - G p₀) z = g (u_sub j z, v_sub j z) - g (p₀.1 z, p₀.2 z) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have h1 := (memLp_comp_lp2_of_linear_bound hg hbound (u_sub j) (v_sub j)).coeFn_toLp
    have h2 := (memLp_comp_lp2_of_linear_bound hg hbound p₀.1 p₀.2).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (G (seq (ns (ms j)))) (G p₀), h1, h2] with z hsub hg1 hg2
    rw [hsub, Pi.sub_apply, hg1, hg2]
  let B : α → ℝ := fun z ↦
    (L * (2 + 2 * ‖p₀.1 z‖ + 2 * ‖p₀.2 z‖ + ‖U_dom z‖ + ‖V_dom z‖)) ^ 2
  have hB_memLp : MemLp (fun z ↦ L * (2 + 2 * ‖p₀.1 z‖ + 2 * ‖p₀.2 z‖ + ‖U_dom z‖ + ‖V_dom z‖))
      2 μ :=
    (((((memLp_const (2 : ℝ)).add ((Lp.memLp p₀.1).norm.const_mul 2)).add
      ((Lp.memLp p₀.2).norm.const_mul 2)).add (Lp.memLp U_dom).norm).add
      (Lp.memLp V_dom).norm).const_mul L
  have hB_int : Integrable B μ := hB_memLp.integrable_sq
  have hae_conv_and_dom : ∀ᵐ z ∂μ,
      Tendsto (fun j ↦ ‖(G (seq (ns (ms j))) - G p₀) z‖ ^ 2) atTop (𝓝 0) ∧
        ∀ j : ℕ, ‖‖(G (seq (ns (ms j))) - G p₀) z‖ ^ 2‖ ≤ B z := by
    filter_upwards [hU_hasSum, hV_hasSum, hdu_hasSum, hdv_hasSum,
      hdu_coe, hdv_coe, hdun_coe, hdvn_coe, hG_coe] with
      z hU hV hdu_s hdv_s hdu_c hdv_c hdun_c hdvn_c hG_c
    have hdu_zero : Tendsto (fun j ↦ du j z) atTop (𝓝 0) := hdu_s.summable.tendsto_atTop_zero
    have hdv_zero : Tendsto (fun j ↦ dv j z) atTop (𝓝 0) := hdv_s.summable.tendsto_atTop_zero
    have hu_lim : Tendsto (fun j ↦ u_sub j z) atTop (𝓝 (p₀.1 z)) := by
      have h := hdu_zero.add (tendsto_const_nhds (x := p₀.1 z))
      rw [zero_add] at h
      exact h.congr fun j ↦ by rw [hdu_c j, sub_add_cancel]
    have hv_lim : Tendsto (fun j ↦ v_sub j z) atTop (𝓝 (p₀.2 z)) := by
      have h := hdv_zero.add (tendsto_const_nhds (x := p₀.2 z))
      rw [zero_add] at h
      exact h.congr fun j ↦ by rw [hdv_c j, sub_add_cancel]
    have hg_lim : Tendsto (fun j ↦ g (u_sub j z, v_sub j z) - g (p₀.1 z, p₀.2 z))
        atTop (𝓝 0) := by
      have hc : Tendsto (fun j ↦ g (u_sub j z, v_sub j z)) atTop (𝓝 (g (p₀.1 z, p₀.2 z))) :=
        (hg.tendsto (p₀.1 z, p₀.2 z)).comp (hu_lim.prodMk_nhds hv_lim)
      have hsub := hc.sub (tendsto_const_nhds (x := g (p₀.1 z, p₀.2 z)))
      rwa [sub_self] at hsub
    have hnorm_sq_lim : Tendsto (fun j ↦ ‖(G (seq (ns (ms j))) - G p₀) z‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ ‖g (u_sub j z, v_sub j z) - g (p₀.1 z, p₀.2 z)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          using hg_lim.norm.pow 2
      exact h0.congr fun j ↦ by rw [hG_c j]
    refine ⟨hnorm_sq_lim, fun j ↦ ?_⟩
    have hdu_le_U : ‖du j z‖ ≤ ‖U_dom z‖ := by
      have hle : du_norm j z ≤ U_dom z :=
        le_hasSum hU j (fun k _ ↦ by rw [hdun_c k]; exact norm_nonneg _)
      rw [hdun_c j] at hle
      exact hle.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
    have hdv_le_V : ‖dv j z‖ ≤ ‖V_dom z‖ := by
      have hle : dv_norm j z ≤ V_dom z :=
        le_hasSum hV j (fun k _ ↦ by rw [hdvn_c k]; exact norm_nonneg _)
      rw [hdvn_c j] at hle
      exact hle.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
    have hu_le : ‖u_sub j z‖ ≤ ‖p₀.1 z‖ + ‖U_dom z‖ := by
      have heq : u_sub j z = p₀.1 z + du j z := by rw [hdu_c j]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add_right hdu_le_U _)
    have hv_le : ‖v_sub j z‖ ≤ ‖p₀.2 z‖ + ‖V_dom z‖ := by
      have heq : v_sub j z = p₀.2 z + dv j z := by rw [hdv_c j]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add_right hdv_le_V _)
    have hdiff_le : ‖(G (seq (ns (ms j))) - G p₀) z‖ ≤
        L * (2 + 2 * ‖p₀.1 z‖ + 2 * ‖p₀.2 z‖ + ‖U_dom z‖ + ‖V_dom z‖) := by
      rw [hG_c j]
      calc ‖g (u_sub j z, v_sub j z) - g (p₀.1 z, p₀.2 z)‖
          ≤ ‖g (u_sub j z, v_sub j z)‖ + ‖g (p₀.1 z, p₀.2 z)‖ := norm_sub_le _ _
        _ ≤ L * (1 + ‖u_sub j z‖ + ‖v_sub j z‖) + L * (1 + ‖p₀.1 z‖ + ‖p₀.2 z‖) :=
            add_le_add (hbound _ _) (hbound _ _)
        _ ≤ L * (1 + (‖p₀.1 z‖ + ‖U_dom z‖) + (‖p₀.2 z‖ + ‖V_dom z‖)) +
              L * (1 + ‖p₀.1 z‖ + ‖p₀.2 z‖) := by
            have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hu_le 1) hv_le) hL
            linarith
        _ = L * (2 + 2 * ‖p₀.1 z‖ + 2 * ‖p₀.2 z‖ + ‖U_dom z‖ + ‖V_dom z‖) := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
  have hint_lim : Tendsto (fun j ↦ ∫ z, ‖(G (seq (ns (ms j))) - G p₀) z‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence B
      (fun j ↦ (Lp.memLp (G (seq (ns (ms j))) - G p₀)).norm.integrable_sq.aestronglyMeasurable)
      hB_int
      (fun j ↦ hae_conv_and_dom.mono fun _ hz ↦ hz.2 j)
      (hae_conv_and_dom.mono fun _ hz ↦ hz.1)
  rw [integral_zero] at hint_lim
  exact hint_lim.congr fun j ↦ Lp.integral_norm_sq_eq_norm_sq (G (seq (ns (ms j))) - G p₀)

end NemytskiiBasic

section NemytskiiL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrability of `z ↦ F (u z, v z)` on `L²(μ; E)` for `C¹` `F` with linear gradient growth. -/
theorem integrable_comp_lp2 [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : Lp E 2 μ) :
    Integrable (fun z ↦ F (u z, v z)) μ := by
  obtain ⟨L, hL, hgrad⟩ := hlin
  obtain ⟨_, _, hquad⟩ := exists_quad_bound_of_linear_grad_bound hF hL hgrad
  exact integrable_comp_lp2_of_quad hF.continuous hquad u v

/-- Square-integrability of `z ↦ potentialGrad₁ F (u z) (v z)` under `C¹` regularity and linear
gradient growth. -/
theorem memLp_potentialGrad₁_comp_lp2 [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hbound : ∀ x y : E, ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : Lp E 2 μ) :
    MemLp (fun z ↦ potentialGrad₁ F (u z) (v z)) 2 μ :=
  memLp_comp_lp2_of_linear_bound (continuous_potentialGrad₁ hF) hbound u v

/-- Square-integrability of `z ↦ potentialGrad₂ F (u z) (v z)` under `C¹` regularity and linear
gradient growth. -/
theorem memLp_potentialGrad₂_comp_lp2 [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hbound : ∀ x y : E, ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : Lp E 2 μ) :
    MemLp (fun z ↦ potentialGrad₂ F (u z) (v z)) 2 μ :=
  memLp_comp_lp2_of_linear_bound (continuous_potentialGrad₂ hF) hbound u v

/-- First Nemytskii superposition gradient operator `Lp E 2 μ → Lp E 2 μ → Lp E 2 μ`, sending
`(u, v)` to the `L²` equivalence class of `z ↦ potentialGrad₁ F (u z) (v z)` when square-integrable
(and `0` otherwise). -/
def nemytskiiGrad₁ (μ : Measure α) (F : E × E → ℝ) (u v : Lp E 2 μ) : Lp E 2 μ := by
  classical
  exact if h : MemLp (fun z ↦ potentialGrad₁ F (u z) (v z)) 2 μ then
    h.toLp (fun z ↦ potentialGrad₁ F (u z) (v z))
  else 0

/-- Definitional unfolding of `nemytskiiGrad₁`. -/
theorem nemytskiiGrad₁_def (μ : Measure α) (F : E × E → ℝ) (u v : Lp E 2 μ) :
    nemytskiiGrad₁ μ F u v =
      let _ := Classical.propDecidable (MemLp (fun z ↦ potentialGrad₁ F (u z) (v z)) 2 μ)
      if h : MemLp (fun z ↦ potentialGrad₁ F (u z) (v z)) 2 μ then
        h.toLp (fun z ↦ potentialGrad₁ F (u z) (v z))
      else 0 := by
  rfl

/-- Second Nemytskii superposition gradient operator `Lp E 2 μ → Lp E 2 μ → Lp E 2 μ`, sending
`(u, v)` to the `L²` equivalence class of `z ↦ potentialGrad₂ F (u z) (v z)` when square-integrable
(and `0` otherwise). -/
def nemytskiiGrad₂ (μ : Measure α) (F : E × E → ℝ) (u v : Lp E 2 μ) : Lp E 2 μ := by
  classical
  exact if h : MemLp (fun z ↦ potentialGrad₂ F (u z) (v z)) 2 μ then
    h.toLp (fun z ↦ potentialGrad₂ F (u z) (v z))
  else 0

/-- Definitional unfolding of `nemytskiiGrad₂`. -/
theorem nemytskiiGrad₂_def (μ : Measure α) (F : E × E → ℝ) (u v : Lp E 2 μ) :
    nemytskiiGrad₂ μ F u v =
      let _ := Classical.propDecidable (MemLp (fun z ↦ potentialGrad₂ F (u z) (v z)) 2 μ)
      if h : MemLp (fun z ↦ potentialGrad₂ F (u z) (v z)) 2 μ then
        h.toLp (fun z ↦ potentialGrad₂ F (u z) (v z))
      else 0 := by
  rfl

/-- Explicit `MemLp.toLp` representation of `nemytskiiGrad₁` when `MemLp` holds. -/
theorem nemytskiiGrad₁_eq_toLp {F : E × E → ℝ} {u v : Lp E 2 μ}
    (h : MemLp (fun z ↦ potentialGrad₁ F (u z) (v z)) 2 μ) :
    nemytskiiGrad₁ μ F u v = h.toLp (fun z ↦ potentialGrad₁ F (u z) (v z)) := by
  rw [nemytskiiGrad₁_def]
  split_ifs
  rfl

/-- Explicit `MemLp.toLp` representation of `nemytskiiGrad₂` when `MemLp` holds. -/
theorem nemytskiiGrad₂_eq_toLp {F : E × E → ℝ} {u v : Lp E 2 μ}
    (h : MemLp (fun z ↦ potentialGrad₂ F (u z) (v z)) 2 μ) :
    nemytskiiGrad₂ μ F u v = h.toLp (fun z ↦ potentialGrad₂ F (u z) (v z)) := by
  rw [nemytskiiGrad₂_def]
  split_ifs
  rfl

/-- Almost-everywhere evaluation `(nemytskiiGrad₁ μ F u v) z = potentialGrad₁ F (u z) (v z)`
whenever `z ↦ potentialGrad₁ F (u z) (v z)` belongs to `L²(μ; E)`. -/
theorem coeFn_nemytskiiGrad₁_of_memLp {F : E × E → ℝ} {u v : Lp E 2 μ}
    (h : MemLp (fun z ↦ potentialGrad₁ F (u z) (v z)) 2 μ) :
    (nemytskiiGrad₁ μ F u v : α → E) =ᵐ[μ] fun z ↦ potentialGrad₁ F (u z) (v z) := by
  rw [nemytskiiGrad₁_eq_toLp h]
  exact h.coeFn_toLp

/-- Almost-everywhere evaluation `(nemytskiiGrad₂ μ F u v) z = potentialGrad₂ F (u z) (v z)`
whenever `z ↦ potentialGrad₂ F (u z) (v z)` belongs to `L²(μ; E)`. -/
theorem coeFn_nemytskiiGrad₂_of_memLp {F : E × E → ℝ} {u v : Lp E 2 μ}
    (h : MemLp (fun z ↦ potentialGrad₂ F (u z) (v z)) 2 μ) :
    (nemytskiiGrad₂ μ F u v : α → E) =ᵐ[μ] fun z ↦ potentialGrad₂ F (u z) (v z) := by
  rw [nemytskiiGrad₂_eq_toLp h]
  exact h.coeFn_toLp

/-- Almost-everywhere evaluation of `nemytskiiGrad₁` under `C¹` and linear gradient growth. -/
theorem coeFn_nemytskiiGrad₁ [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : Lp E 2 μ) :
    (nemytskiiGrad₁ μ F u v : α → E) =ᵐ[μ] fun z ↦ potentialGrad₁ F (u z) (v z) := by
  obtain ⟨_, _, hgrad⟩ := hlin
  exact coeFn_nemytskiiGrad₁_of_memLp
    (memLp_potentialGrad₁_comp_lp2 hF (fun x y ↦ (hgrad x y).1) u v)

/-- Almost-everywhere evaluation of `nemytskiiGrad₂` under `C¹` and linear gradient growth. -/
theorem coeFn_nemytskiiGrad₂ [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v : Lp E 2 μ) :
    (nemytskiiGrad₂ μ F u v : α → E) =ᵐ[μ] fun z ↦ potentialGrad₂ F (u z) (v z) := by
  obtain ⟨_, _, hgrad⟩ := hlin
  exact coeFn_nemytskiiGrad₂_of_memLp
    (memLp_potentialGrad₂_comp_lp2 hF (fun x y ↦ (hgrad x y).2) u v)

/-- `L²` inner-product representation `⟪nemytskiiGrad₁ μ F u v, w⟫_ℝ = ∫ z, ⟪potentialGrad₁, w⟫`. -/
theorem inner_nemytskiiGrad₁ [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v w : Lp E 2 μ) :
    ⟪nemytskiiGrad₁ μ F u v, w⟫_ℝ = ∫ z, ⟪potentialGrad₁ F (u z) (v z), w z⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nemytskiiGrad₁ hF hlin u v] with z hz
  rw [hz]

/-- `L²` inner-product representation `⟪nemytskiiGrad₂ μ F u v, w⟫_ℝ = ∫ z, ⟪potentialGrad₂, w⟫`. -/
theorem inner_nemytskiiGrad₂ [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v w : Lp E 2 μ) :
    ⟪nemytskiiGrad₂ μ F u v, w⟫_ℝ = ∫ z, ⟪potentialGrad₂ F (u z) (v z), w z⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nemytskiiGrad₂ hF hlin u v] with z hz
  rw [hz]

/-- **Krasnoselskii continuity** of `(u, v) ↦ nemytskiiGrad₁ μ F u v` from
`Lp E 2 μ × Lp E 2 μ` to `Lp E 2 μ` under `C¹` regularity and linear gradient growth. -/
theorem continuous_nemytskiiGrad₁ [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    Continuous (fun p : Lp E 2 μ × Lp E 2 μ ↦ nemytskiiGrad₁ μ F p.1 p.2) := by
  obtain ⟨L, hL, hgrad⟩ := hlin
  have hcont := continuous_superposition_lp2 (μ := μ)
    (continuous_potentialGrad₁ hF) hL (fun x y : E ↦ (hgrad x y).1)
  refine hcont.congr fun p ↦ ?_
  exact (nemytskiiGrad₁_eq_toLp
    (memLp_potentialGrad₁_comp_lp2 hF (fun x y ↦ (hgrad x y).1) p.1 p.2)).symm

/-- **Krasnoselskii continuity** of `(u, v) ↦ nemytskiiGrad₂ μ F u v` from
`Lp E 2 μ × Lp E 2 μ` to `Lp E 2 μ` under `C¹` regularity and linear gradient growth. -/
theorem continuous_nemytskiiGrad₂ [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    Continuous (fun p : Lp E 2 μ × Lp E 2 μ ↦ nemytskiiGrad₂ μ F p.1 p.2) := by
  obtain ⟨L, hL, hgrad⟩ := hlin
  have hcont := continuous_superposition_lp2 (μ := μ)
    (continuous_potentialGrad₂ hF) hL (fun x y : E ↦ (hgrad x y).2)
  refine hcont.congr fun p ↦ ?_
  exact (nemytskiiGrad₂_eq_toLp
    (memLp_potentialGrad₂_comp_lp2 hF (fun x y ↦ (hgrad x y).2) p.1 p.2)).symm

/-- Candidate Fréchet derivative of `nemytskiiFunctional μ F` at `(u, v)`, acting on
`(h₁, h₂) ∈ Lp E 2 μ × Lp E 2 μ` by
`⟪nemytskiiGrad₁ μ F u v, h₁⟫_ℝ + ⟪nemytskiiGrad₂ μ F u v, h₂⟫_ℝ`. -/
def nemytskiiFDerivCLM (μ : Measure α) (F : E × E → ℝ)
    (p : Lp E 2 μ × Lp E 2 μ) : (Lp E 2 μ × Lp E 2 μ) →L[ℝ] ℝ :=
  ((innerSL ℝ (nemytskiiGrad₁ μ F p.1 p.2)).comp
    (ContinuousLinearMap.fst ℝ (Lp E 2 μ) (Lp E 2 μ))) +
  ((innerSL ℝ (nemytskiiGrad₂ μ F p.1 p.2)).comp
    (ContinuousLinearMap.snd ℝ (Lp E 2 μ) (Lp E 2 μ)))

/-- Definitional unfolding of `nemytskiiFDerivCLM`. -/
theorem nemytskiiFDerivCLM_def (μ : Measure α) (F : E × E → ℝ) (p : Lp E 2 μ × Lp E 2 μ) :
    nemytskiiFDerivCLM μ F p =
      ((innerSL ℝ (nemytskiiGrad₁ μ F p.1 p.2)).comp
        (ContinuousLinearMap.fst ℝ (Lp E 2 μ) (Lp E 2 μ))) +
      ((innerSL ℝ (nemytskiiGrad₂ μ F p.1 p.2)).comp
        (ContinuousLinearMap.snd ℝ (Lp E 2 μ) (Lp E 2 μ))) := by
  rfl

/-- Evaluation of `nemytskiiFDerivCLM μ F (u, v)` on `(h₁, h₂)`. -/
@[simp, grind =]
theorem nemytskiiFDerivCLM_apply (μ : Measure α) (F : E × E → ℝ)
    (u v h₁ h₂ : Lp E 2 μ) :
    nemytskiiFDerivCLM μ F (u, v) (h₁, h₂) =
      ⟪nemytskiiGrad₁ μ F u v, h₁⟫_ℝ + ⟪nemytskiiGrad₂ μ F u v, h₂⟫_ℝ := by
  rw [nemytskiiFDerivCLM_def]
  rfl

/-- Continuity of `p ↦ nemytskiiFDerivCLM μ F p` in operator norm under `C¹` and linear gradient
growth. -/
theorem continuous_nemytskiiFDerivCLM [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    Continuous (nemytskiiFDerivCLM μ F) := by
  have hc₁ : Continuous (fun p : Lp E 2 μ × Lp E 2 μ ↦
      innerSL ℝ (nemytskiiGrad₁ μ F p.1 p.2)) :=
    (InnerProductSpace.toDualMap ℝ (Lp E 2 μ)).continuous.comp (continuous_nemytskiiGrad₁ hF hlin)
  have hc₂ : Continuous (fun p : Lp E 2 μ × Lp E 2 μ ↦
      innerSL ℝ (nemytskiiGrad₂ μ F p.1 p.2)) :=
    (InnerProductSpace.toDualMap ℝ (Lp E 2 μ)).continuous.comp (continuous_nemytskiiGrad₂ hF hlin)
  exact (hc₁.clm_comp continuous_const).add (hc₂.clm_comp continuous_const)

/-- Directional derivative of `t ↦ ∫ z, F (u z + t • h₁ z, v z + t • h₂ z) ∂μ` at any `t₀ : ℝ`. -/
private lemma hasDerivAt_integral_nemytskii_line [IsFiniteMeasure μ]
    {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (u v h₁ h₂ : Lp E 2 μ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z, F (u z + t • h₁ z, v z + t • h₂ z) ∂μ)
      (nemytskiiFDerivCLM μ F (u + t₀ • h₁, v + t₀ • h₂) (h₁, h₂)) t₀ := by
  obtain ⟨L, hL, hgrad⟩ := hlin
  have hlin' : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) := ⟨L, hL, hgrad⟩
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  let Φ : ℝ → α → ℝ := fun t z ↦ F (u z + t • h₁ z, v z + t • h₂ z)
  let Φ' : ℝ → α → ℝ := fun t z ↦
    ⟪potentialGrad₁ F (u z + t • h₁ z) (v z + t • h₂ z), h₁ z⟫_ℝ +
      ⟪potentialGrad₂ F (u z + t • h₁ z) (v z + t • h₂ z), h₂ z⟫_ℝ
  set R_t : ℝ := |t₀| + 1
  have hRt : 0 ≤ R_t := by positivity
  let bound : α → ℝ := fun z ↦
    L * (1 + ‖u z‖ + ‖v z‖ + R_t * ‖h₁ z‖ + R_t * ‖h₂ z‖) * (‖h₁ z‖ + ‖h₂ z‖)
  have hbound_int : Integrable bound μ := by
    have hm1 : MemLp (fun z ↦ L * (1 + ‖u z‖ + ‖v z‖ + R_t * ‖h₁ z‖ + R_t * ‖h₂ z‖)) 2 μ :=
      (((((memLp_const (1 : ℝ)).add (Lp.memLp u).norm).add (Lp.memLp v).norm).add
        ((Lp.memLp h₁).norm.const_mul R_t)).add
        ((Lp.memLp h₂).norm.const_mul R_t)).const_mul L
    have hm2 : MemLp (fun z ↦ ‖h₁ z‖ + ‖h₂ z‖) 2 μ :=
      (Lp.memLp h₁).norm.add (Lp.memLp h₂).norm
    exact hm1.integrable_mul hm2
  have hae_ut : ∀ t : ℝ, ∀ᵐ z ∂μ, (u + t • h₁ : Lp E 2 μ) z = u z + t • h₁ z := fun t ↦ by
    filter_upwards [Lp.coeFn_add u (t • h₁), Lp.coeFn_smul t h₁] with z hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  have hae_vt : ∀ t : ℝ, ∀ᵐ z ∂μ, (v + t • h₂ : Lp E 2 μ) z = v z + t • h₂ z := fun t ↦ by
    filter_upwards [Lp.coeFn_add v (t • h₂), Lp.coeFn_smul t h₂] with z hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  have hΦ_meas : ∀ t : ℝ, AEStronglyMeasurable (Φ t) μ := fun t ↦ by
    have hm_u : AEStronglyMeasurable (fun z ↦ u z + t • h₁ z) μ :=
      (Lp.aestronglyMeasurable u).add ((Lp.aestronglyMeasurable h₁).const_smul t)
    have hm_v : AEStronglyMeasurable (fun z ↦ v z + t • h₂ z) μ :=
      (Lp.aestronglyMeasurable v).add ((Lp.aestronglyMeasurable h₂).const_smul t)
    exact hF.continuous.comp_aestronglyMeasurable (hm_u.prodMk hm_v)
  have hΦ_int : Integrable (Φ t₀) μ := by
    refine (integrable_comp_lp2 hF hlin' (u + t₀ • h₁) (v + t₀ • h₂)).congr ?_
    filter_upwards [hae_ut t₀, hae_vt t₀] with z hu_z hv_z
    change F ((u + t₀ • h₁) z, (v + t₀ • h₂) z) = F (u z + t₀ • h₁ z, v z + t₀ • h₂ z)
    rw [hu_z, hv_z]
  let g₁_lp : Lp E 2 μ := nemytskiiGrad₁ μ F (u + t₀ • h₁) (v + t₀ • h₂)
  let g₂_lp : Lp E 2 μ := nemytskiiGrad₂ μ F (u + t₀ • h₁) (v + t₀ • h₂)
  have hae_i1 : (fun z ↦ ⟪g₁_lp z, h₁ z⟫_ℝ) =ᵐ[μ]
      fun z ↦ ⟪potentialGrad₁ F (u z + t₀ • h₁ z) (v z + t₀ • h₂ z), h₁ z⟫_ℝ := by
    filter_upwards [coeFn_nemytskiiGrad₁ hF hlin' (u + t₀ • h₁) (v + t₀ • h₂),
      hae_ut t₀, hae_vt t₀] with z hg hu_z hv_z
    change g₁_lp z = potentialGrad₁ F ((u + t₀ • h₁) z) ((v + t₀ • h₂) z) at hg
    rw [hg, hu_z, hv_z]
  have hae_i2 : (fun z ↦ ⟪g₂_lp z, h₂ z⟫_ℝ) =ᵐ[μ]
      fun z ↦ ⟪potentialGrad₂ F (u z + t₀ • h₁ z) (v z + t₀ • h₂ z), h₂ z⟫_ℝ := by
    filter_upwards [coeFn_nemytskiiGrad₂ hF hlin' (u + t₀ • h₁) (v + t₀ • h₂),
      hae_ut t₀, hae_vt t₀] with z hg hu_z hv_z
    change g₂_lp z = potentialGrad₂ F ((u + t₀ • h₁) z) ((v + t₀ • h₂) z) at hg
    rw [hg, hu_z, hv_z]
  have hi1 : Integrable (fun z ↦ ⟪g₁_lp z, h₁ z⟫_ℝ) μ := L2.integrable_inner g₁_lp h₁
  have hi2 : Integrable (fun z ↦ ⟪g₂_lp z, h₂ z⟫_ℝ) μ := L2.integrable_inner g₂_lp h₂
  have hΦ'_eq_ae : (fun z ↦ ⟪g₁_lp z, h₁ z⟫_ℝ + ⟪g₂_lp z, h₂ z⟫_ℝ) =ᵐ[μ] Φ' t₀ :=
    hae_i1.add hae_i2
  have hΦ'_meas : AEStronglyMeasurable (Φ' t₀) μ :=
    ((hi1.add hi2).aestronglyMeasurable).congr hΦ'_eq_ae
  have hΦ'_bound : ∀ᵐ z ∂μ, ∀ t ∈ ball t₀ 1, ‖Φ' t z‖ ≤ bound z := by
    refine .of_forall fun z t ht ↦ ?_
    have ht_abs : |t| ≤ R_t := by
      rw [mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t t₀
      dsimp only [R_t]; linarith
    have hu_t : ‖u z + t • h₁ z‖ ≤ ‖u z‖ + R_t * ‖h₁ z‖ := by
      calc ‖u z + t • h₁ z‖ ≤ ‖u z‖ + ‖t • h₁ z‖ := norm_add_le _ _
        _ = ‖u z‖ + |t| * ‖h₁ z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u z‖ + R_t * ‖h₁ z‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)) _
    have hv_t : ‖v z + t • h₂ z‖ ≤ ‖v z‖ + R_t * ‖h₂ z‖ := by
      calc ‖v z + t • h₂ z‖ ≤ ‖v z‖ + ‖t • h₂ z‖ := norm_add_le _ _
        _ = ‖v z‖ + |t| * ‖h₂ z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v z‖ + R_t * ‖h₂ z‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)) _
    obtain ⟨hg1, hg2⟩ := hgrad (u z + t • h₁ z) (v z + t • h₂ z)
    have hsum_le : 1 + ‖u z + t • h₁ z‖ + ‖v z + t • h₂ z‖ ≤
        1 + ‖u z‖ + ‖v z‖ + R_t * ‖h₁ z‖ + R_t * ‖h₂ z‖ := by linarith
    have hb1 := hg1.trans (mul_le_mul_of_nonneg_left hsum_le hL)
    have hb2 := hg2.trans (mul_le_mul_of_nonneg_left hsum_le hL)
    rw [Real.norm_eq_abs]
    calc |Φ' t z|
        ≤ |⟪potentialGrad₁ F (u z + t • h₁ z) (v z + t • h₂ z), h₁ z⟫_ℝ| +
            |⟪potentialGrad₂ F (u z + t • h₁ z) (v z + t • h₂ z), h₂ z⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖potentialGrad₁ F (u z + t • h₁ z) (v z + t • h₂ z)‖ * ‖h₁ z‖ +
            ‖potentialGrad₂ F (u z + t • h₁ z) (v z + t • h₂ z)‖ * ‖h₂ z‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ L * (1 + ‖u z‖ + ‖v z‖ + R_t * ‖h₁ z‖ + R_t * ‖h₂ z‖) * ‖h₁ z‖ +
            L * (1 + ‖u z‖ + ‖v z‖ + R_t * ‖h₁ z‖ + R_t * ‖h₂ z‖) * ‖h₂ z‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
      _ = bound z := by dsimp only [bound]; ring
  have hΦ_deriv : ∀ᵐ z ∂μ, ∀ t ∈ ball t₀ 1, HasDerivAt (Φ · z) (Φ' t z) t := by
    refine .of_forall fun z t _ ↦ ?_
    let γ : ℝ → E × E := fun s ↦ (u z + s • h₁ z, v z + s • h₂ z)
    have h1 : HasDerivAt (fun s : ℝ ↦ u z + s • h₁ z) (h₁ z) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (h₁ z)).const_add (u z)
    have h2 : HasDerivAt (fun s : ℝ ↦ v z + s • h₂ z) (h₂ z) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (h₂ z)).const_add (v z)
    have hγ : HasDerivAt γ (h₁ z, h₂ z) t := h1.prodMk h2
    have hcomp := (hdiff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    rwa [fderiv_pair_eq_inner_potentialGrad] at hcomp
  obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds t₀ zero_lt_one) (.of_forall hΦ_meas) hΦ_int hΦ'_meas
    hΦ'_bound hbound_int hΦ_deriv
  refine hd_int.congr_deriv ?_
  rw [← integral_congr_ae hΦ'_eq_ae, integral_add hi1 hi2, ← L2.inner_def, ← L2.inner_def]
  exact (nemytskiiFDerivCLM_apply μ F (u + t₀ • h₁) (v + t₀ • h₂) h₁ h₂).symm

/-- Directional integral-increment identity along `[0, 1]`: for any `p, h ∈ Lp E 2 μ × Lp E 2 μ`,
`N(p + h) - N(p) = ∫ t in (0:ℝ)..1, nemytskiiFDerivCLM μ F (p + t • h) h`. -/
private lemma nemytskiiFunctional_add_sub_eq_intervalIntegral [IsFiniteMeasure μ]
    {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (p h : Lp E 2 μ × Lp E 2 μ) :
    nemytskiiFunctional μ F (p + h) - nemytskiiFunctional μ F p =
      ∫ t in (0 : ℝ)..1, nemytskiiFDerivCLM μ F (p + t • h) h := by
  let Φ : ℝ → α → ℝ := fun t z ↦ F (p.1 z + t • h.1 z, p.2 z + t • h.2 z)
  have hhasDeriv : ∀ t₀ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ ∫ z, Φ t z ∂μ) (nemytskiiFDerivCLM μ F (p + t₀ • h) h) t₀ :=
    fun t₀ _ ↦ hasDerivAt_integral_nemytskii_line hF hlin p.1 p.2 h.1 h.2 t₀
  have hcont_deriv : Continuous (fun t : ℝ ↦ nemytskiiFDerivCLM μ F (p + t • h) h) := by
    have hc_curve : Continuous (fun t : ℝ ↦ p + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((continuous_nemytskiiFDerivCLM hF hlin).comp hc_curve).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhasDeriv
    (hcont_deriv.intervalIntegrable 0 1)
  rw [hftc]
  have h1_eq : ∫ z, Φ 1 z ∂μ = nemytskiiFunctional μ F (p + h) := by
    rw [nemytskiiFunctional_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add p.1 h.1, Lp.coeFn_add p.2 h.2] with z hu_z hv_z
    dsimp only [Φ]
    rw [one_smul, one_smul, ← Pi.add_apply, ← hu_z, ← Pi.add_apply, ← hv_z]
    rfl
  have h0_eq : ∫ z, Φ 0 z ∂μ = nemytskiiFunctional μ F p := by
    rw [nemytskiiFunctional_def]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [Φ]
    rw [zero_smul, add_zero, zero_smul, add_zero]
  rw [h1_eq, h0_eq]

/-- **Fréchet differentiability** of `nemytskiiFunctional μ F` on `Lp E 2 μ × Lp E 2 μ`:
for every `(u, v) ∈ Lp E 2 μ × Lp E 2 μ`, `nemytskiiFunctional μ F` has Fréchet derivative
`nemytskiiFDerivCLM μ F (u, v)` given by
`(h₁, h₂) ↦ ⟪nemytskiiGrad₁ μ F u v, h₁⟫_ℝ + ⟪nemytskiiGrad₂ μ F u v, h₂⟫_ℝ`. -/
theorem hasFDerivAt_nemytskiiFunctional [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (p : Lp E 2 μ × Lp E 2 μ) :
    HasFDerivAt (nemytskiiFunctional μ F) (nemytskiiFDerivCLM μ F p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hcont_G := continuous_nemytskiiFDerivCLM (μ := μ) hF hlin
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_G.continuousAt (x := p)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Lp E 2 μ × Lp E 2 μ) hδ_pos] with h hh
  have hh_norm : ‖h‖ < δ := by simpa only [mem_ball_zero_iff] using hh
  have hrem_eq : nemytskiiFunctional μ F (p + h) - nemytskiiFunctional μ F p -
      nemytskiiFDerivCLM μ F p h =
      ∫ t in (0 : ℝ)..1, (nemytskiiFDerivCLM μ F (p + t • h) - nemytskiiFDerivCLM μ F p) h := by
    rw [nemytskiiFunctional_add_sub_eq_intervalIntegral hF hlin p h]
    have hc_curve : Continuous (fun t : ℝ ↦ p + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ nemytskiiFDerivCLM μ F (p + t • h) h)
        volume 0 1 :=
      ((hcont_G.comp hc_curve).clm_apply continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ nemytskiiFDerivCLM μ F p h) volume 0 1 :=
      intervalIntegrable_const
    have hconst_int : ∫ _ in (0 : ℝ)..1, nemytskiiFDerivCLM μ F p h =
        nemytskiiFDerivCLM μ F p h := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [← hconst_int, ← intervalIntegral.integral_sub hint1 hint2]
    rfl
  rw [hrem_eq]
  have hbound_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(nemytskiiFDerivCLM μ F (p + t • h) - nemytskiiFDerivCLM μ F p) h‖ ≤ ε * ‖h‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hdist_pt : dist (p + t • h) p < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht1).trans_lt hh_norm
    have hop_lt : ‖nemytskiiFDerivCLM μ F (p + t • h) - nemytskiiFDerivCLM μ F p‖ < ε := by
      simpa only [dist_eq_norm] using hδ hdist_pt
    calc ‖(nemytskiiFDerivCLM μ F (p + t • h) - nemytskiiFDerivCLM μ F p) h‖
        ≤ ‖nemytskiiFDerivCLM μ F (p + t • h) - nemytskiiFDerivCLM μ F p‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hop_lt.le (norm_nonneg h)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_t
  simpa only [sub_zero, abs_one, mul_one] using hint_le

/-- Explicit `fderiv` formula for `nemytskiiFunctional μ F`. -/
theorem fderiv_nemytskiiFunctional [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    (p : Lp E 2 μ × Lp E 2 μ) :
    fderiv ℝ (nemytskiiFunctional μ F) p = nemytskiiFDerivCLM μ F p :=
  (hasFDerivAt_nemytskiiFunctional hF hlin p).fderiv

/-- **`C¹` Fréchet regularity** of `nemytskiiFunctional μ F` on `Lp E 2 μ × Lp E 2 μ` under
`C¹` regularity of `F` and linear growth of `potentialGrad₁, potentialGrad₂`. -/
theorem contDiff_one_nemytskiiFunctional [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖)) :
    ContDiff ℝ 1 (nemytskiiFunctional μ F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_nemytskiiFunctional hF hlin p).differentiableAt, ?_⟩
  have heq : fderiv ℝ (nemytskiiFunctional μ F) = nemytskiiFDerivCLM μ F :=
    funext (fderiv_nemytskiiFunctional hF hlin)
  rw [heq]
  exact continuous_nemytskiiFDerivCLM hF hlin

/-- **`L²` monotonicity transfer for `nemytskiiGrad₁`**: pointwise `(H2)` upper monotonicity of
`potentialGrad₁ F` integrates via Cauchy–Schwarz to
`⟪nemytskiiGrad₁ μ F u v - nemytskiiGrad₁ μ F u' v', u - u'⟫_ℝ ≤
  m₁₁ * ‖u - u'‖ ^ 2 + m₁₂ * ‖u - u'‖ * ‖v - v'‖`. -/
theorem inner_nemytskiiGrad₁_sub_le [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {m₁₁ m₁₂ : ℝ} (hm₁₂ : 0 ≤ m₁₂)
    (hmono₁ : ∀ x y x' y' : E,
      ⟪potentialGrad₁ F x y - potentialGrad₁ F x' y', x - x'⟫_ℝ ≤
        m₁₁ * ‖x - x'‖ ^ 2 + m₁₂ * ‖x - x'‖ * ‖y - y'‖)
    (u v u' v' : Lp E 2 μ) :
    ⟪nemytskiiGrad₁ μ F u v - nemytskiiGrad₁ μ F u' v', u - u'⟫_ℝ ≤
      m₁₁ * ‖u - u'‖ ^ 2 + m₁₂ * ‖u - u'‖ * ‖v - v'‖ := by
  have hint_lhs : Integrable
      (fun z ↦ ⟪(nemytskiiGrad₁ μ F u v - nemytskiiGrad₁ μ F u' v') z, (u - u') z⟫_ℝ) μ :=
    L2.integrable_inner (nemytskiiGrad₁ μ F u v - nemytskiiGrad₁ μ F u' v') (u - u')
  have hint_sq : Integrable (fun z ↦ ‖(u - u') z‖ ^ 2) μ := (Lp.memLp (u - u')).norm.integrable_sq
  have hint_prod : Integrable (fun z ↦ ‖(u - u') z‖ * ‖(v - v') z‖) μ :=
    (Lp.memLp (u - u')).norm.integrable_mul (Lp.memLp (v - v')).norm
  have hint_rhs : Integrable
      (fun z ↦ m₁₁ * ‖(u - u') z‖ ^ 2 + m₁₂ * (‖(u - u') z‖ * ‖(v - v') z‖)) μ :=
    (hint_sq.const_mul m₁₁).add (hint_prod.const_mul m₁₂)
  have hae_le : ∀ᵐ z ∂μ,
      ⟪(nemytskiiGrad₁ μ F u v - nemytskiiGrad₁ μ F u' v') z, (u - u') z⟫_ℝ ≤
        m₁₁ * ‖(u - u') z‖ ^ 2 + m₁₂ * (‖(u - u') z‖ * ‖(v - v') z‖) := by
    filter_upwards [Lp.coeFn_sub (nemytskiiGrad₁ μ F u v) (nemytskiiGrad₁ μ F u' v'),
      coeFn_nemytskiiGrad₁ hF hlin u v, coeFn_nemytskiiGrad₁ hF hlin u' v',
      Lp.coeFn_sub u u', Lp.coeFn_sub v v'] with z hsub_g hg1 hg2 hsub_u hsub_v
    rw [hsub_g, Pi.sub_apply, hg1, hg2, hsub_u, Pi.sub_apply, hsub_v, Pi.sub_apply]
    linarith [hmono₁ (u z) (v z) (u' z) (v' z)]
  rw [L2.inner_def]
  calc ∫ z, ⟪(nemytskiiGrad₁ μ F u v - nemytskiiGrad₁ μ F u' v') z, (u - u') z⟫_ℝ ∂μ
      ≤ ∫ z, (m₁₁ * ‖(u - u') z‖ ^ 2 + m₁₂ * (‖(u - u') z‖ * ‖(v - v') z‖)) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs hae_le
    _ = m₁₁ * (∫ z, ‖(u - u') z‖ ^ 2 ∂μ) + m₁₂ * (∫ z, ‖(u - u') z‖ * ‖(v - v') z‖ ∂μ) := by
        rw [integral_add (hint_sq.const_mul m₁₁) (hint_prod.const_mul m₁₂),
          integral_const_mul, integral_const_mul]
    _ ≤ m₁₁ * ‖u - u'‖ ^ 2 + m₁₂ * (‖u - u'‖ * ‖v - v'‖) := by
        rw [Lp.integral_norm_sq_eq_norm_sq]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le_lp2 (u - u') (v - v')) hm₁₂)
    _ = m₁₁ * ‖u - u'‖ ^ 2 + m₁₂ * ‖u - u'‖ * ‖v - v'‖ := by ring

/-- **`L²` monotonicity transfer for `nemytskiiGrad₂`**: pointwise `(H2)` lower monotonicity of
`potentialGrad₂ F` integrates via Cauchy–Schwarz to
`-(m₂₂ * ‖v - v'‖ ^ 2 + m₂₁ * ‖u - u'‖ * ‖v - v'‖) ≤
  ⟪nemytskiiGrad₂ μ F u v - nemytskiiGrad₂ μ F u' v', v - v'⟫_ℝ`. -/
theorem inner_nemytskiiGrad₂_sub_ge [IsFiniteMeasure μ] {F : E × E → ℝ} (hF : ContDiff ℝ 1 F)
    (hlin : ∃ L ≥ 0, ∀ x y : E,
      ‖potentialGrad₁ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖) ∧
        ‖potentialGrad₂ F x y‖ ≤ L * (1 + ‖x‖ + ‖y‖))
    {m₂₁ m₂₂ : ℝ} (hm₂₁ : 0 ≤ m₂₁)
    (hmono₂ : ∀ x y x' y' : E,
      -(m₂₂ * ‖y - y'‖ ^ 2 + m₂₁ * ‖x - x'‖ * ‖y - y'‖) ≤
        ⟪potentialGrad₂ F x y - potentialGrad₂ F x' y', y - y'⟫_ℝ)
    (u v u' v' : Lp E 2 μ) :
    -(m₂₂ * ‖v - v'‖ ^ 2 + m₂₁ * ‖u - u'‖ * ‖v - v'‖) ≤
      ⟪nemytskiiGrad₂ μ F u v - nemytskiiGrad₂ μ F u' v', v - v'⟫_ℝ := by
  have hint_rhs : Integrable
      (fun z ↦ ⟪(nemytskiiGrad₂ μ F u v - nemytskiiGrad₂ μ F u' v') z, (v - v') z⟫_ℝ) μ :=
    L2.integrable_inner (nemytskiiGrad₂ μ F u v - nemytskiiGrad₂ μ F u' v') (v - v')
  have hint_sq : Integrable (fun z ↦ ‖(v - v') z‖ ^ 2) μ := (Lp.memLp (v - v')).norm.integrable_sq
  have hint_prod : Integrable (fun z ↦ ‖(u - u') z‖ * ‖(v - v') z‖) μ :=
    (Lp.memLp (u - u')).norm.integrable_mul (Lp.memLp (v - v')).norm
  have hint_lhs : Integrable
      (fun z ↦ -(m₂₂ * ‖(v - v') z‖ ^ 2 + m₂₁ * (‖(u - u') z‖ * ‖(v - v') z‖))) μ :=
    ((hint_sq.const_mul m₂₂).add (hint_prod.const_mul m₂₁)).neg
  have hae_ge : ∀ᵐ z ∂μ,
      -(m₂₂ * ‖(v - v') z‖ ^ 2 + m₂₁ * (‖(u - u') z‖ * ‖(v - v') z‖)) ≤
        ⟪(nemytskiiGrad₂ μ F u v - nemytskiiGrad₂ μ F u' v') z, (v - v') z⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub (nemytskiiGrad₂ μ F u v) (nemytskiiGrad₂ μ F u' v'),
      coeFn_nemytskiiGrad₂ hF hlin u v, coeFn_nemytskiiGrad₂ hF hlin u' v',
      Lp.coeFn_sub u u', Lp.coeFn_sub v v'] with z hsub_g hg1 hg2 hsub_u hsub_v
    rw [hsub_g, Pi.sub_apply, hg1, hg2, hsub_u, Pi.sub_apply, hsub_v, Pi.sub_apply]
    linarith [hmono₂ (u z) (v z) (u' z) (v' z)]
  rw [L2.inner_def]
  calc -(m₂₂ * ‖v - v'‖ ^ 2 + m₂₁ * ‖u - u'‖ * ‖v - v'‖)
      = -(m₂₂ * ‖v - v'‖ ^ 2 + m₂₁ * (‖u - u'‖ * ‖v - v'‖)) := by ring
    _ ≤ -(m₂₂ * (∫ z, ‖(v - v') z‖ ^ 2 ∂μ) +
          m₂₁ * (∫ z, ‖(u - u') z‖ * ‖(v - v') z‖ ∂μ)) := by
        rw [Lp.integral_norm_sq_eq_norm_sq]
        exact neg_le_neg (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le_lp2 (u - u') (v - v')) hm₂₁))
    _ = ∫ z, -(m₂₂ * ‖(v - v') z‖ ^ 2 + m₂₁ * (‖(u - u') z‖ * ‖(v - v') z‖)) ∂μ := by
        rw [integral_neg, integral_add (hint_sq.const_mul m₂₂) (hint_prod.const_mul m₂₁),
          integral_const_mul, integral_const_mul]
    _ ≤ ∫ z, ⟪(nemytskiiGrad₂ μ F u v - nemytskiiGrad₂ μ F u' v') z, (v - v') z⟫_ℝ ∂μ :=
        integral_mono_ae hint_lhs hint_rhs hae_ge

end NemytskiiL2

/-! ### 3. Componentwise `PiLp 2` Bridge to `Lp (EuclideanSpace ℝ (Fin N)) 2 μ` -/

section EuclideanLpBridge

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {N : ℕ}

private def eucSingleCLM (i : Fin N) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) i)

private def eucProjCLM (i : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i

private def piLpToLpEuclideanCLM (μ : Measure α) :
    PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ) →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) 2 μ :=
  ∑ i : Fin N,
    ((eucSingleCLM i).compLpL 2 μ).comp (PiLp.proj 2 (fun _ : Fin N ↦ Lp ℝ 2 μ) i)

private def lpEuclideanToPiLpCLM (μ : Measure α) :
    Lp (EuclideanSpace ℝ (Fin N)) 2 μ →L[ℝ] PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ Lp ℝ 2 μ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N ↦ (eucProjCLM i).compLpL 2 μ)

private lemma lpEuclideanToPiLpCLM_apply (w : Lp (EuclideanSpace ℝ (Fin N)) 2 μ) (j : Fin N) :
    lpEuclideanToPiLpCLM μ w j = (eucProjCLM j).compLpL 2 μ w :=
  rfl

private lemma ae_piLpToLpEuclideanCLM (u : PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ)) :
    ∀ᵐ z ∂μ, ∀ j : Fin N, piLpToLpEuclideanCLM μ u z j = u j z := by
  have hcoord : ∀ i : Fin N,
      ((eucSingleCLM i).compLpL 2 μ (u i) : α → EuclideanSpace ℝ (Fin N)) =ᵐ[μ]
        fun z ↦ PiLp.single 2 i (u i z) := fun i ↦ by
    filter_upwards [(eucSingleCLM i).coeFn_compLpL (u i)] with z hz
    rw [hz]; rfl
  have hsum_fn : piLpToLpEuclideanCLM μ u =
      ∑ i : Fin N, (eucSingleCLM i).compLpL 2 μ (u i) := by
    dsimp only [piLpToLpEuclideanCLM]
    rw [FunLike.coe_sum, Finset.sum_apply]
    rfl
  rw [hsum_fn]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i : Fin N ↦ (eucSingleCLM i).compLpL 2 μ (u i)),
    ae_all_iff.mpr hcoord] with z hsum hcoords j
  rw [hsum]
  have hsingle : ∀ s : Finset (Fin N),
      (∑ i ∈ s, (eucSingleCLM i).compLpL 2 μ (u i) z) j =
        ∑ i ∈ s, (PiLp.single 2 i (u i z) : EuclideanSpace ℝ (Fin N)) j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha, hcoords a]
  rw [hsingle Finset.univ]
  have hite : ∀ i : Fin N,
      (PiLp.single 2 i (u i z) : EuclideanSpace ℝ (Fin N)) j =
        if j = i then u i z else 0 := fun i ↦ by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Linear isometric equivalence between componentwise `L²` tuples
`PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ)` (the codomain of `TauCeti.PDE.sobolevH10VecValueL`) and
Bochner vector-valued `Lp (EuclideanSpace ℝ (Fin N)) 2 μ`. -/
def piLp2LpEquivLpEuclidean (μ : Measure α) :
    PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin N)) 2 μ where
  toLinearMap := (piLpToLpEuclideanCLM μ).toLinearMap
  invFun := lpEuclideanToPiLpCLM μ
  left_inv u := by
    ext j : 1
    apply Lp.ext
    change (lpEuclideanToPiLpCLM μ (piLpToLpEuclideanCLM μ u) j : α → ℝ) =ᵐ[μ] (u j : α → ℝ)
    rw [lpEuclideanToPiLpCLM_apply]
    filter_upwards [(eucProjCLM j).coeFn_compLpL (piLpToLpEuclideanCLM μ u),
      ae_piLpToLpEuclideanCLM u] with z h1 h2
    rw [h1]
    exact h2 j
  right_inv w := by
    apply Lp.ext
    change (piLpToLpEuclideanCLM μ (lpEuclideanToPiLpCLM μ w) : α → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ] (w : α → EuclideanSpace ℝ (Fin N))
    have hcoord : ∀ᵐ z ∂μ, ∀ j : Fin N, (lpEuclideanToPiLpCLM μ w j : α → ℝ) z = w z j :=
      ae_all_iff.mpr fun j ↦ (eucProjCLM j).coeFn_compLpL w
    filter_upwards [ae_piLpToLpEuclideanCLM (lpEuclideanToPiLpCLM μ w), hcoord] with z h1 h2
    ext j
    rw [h1 j, h2 j]
  norm_map' u := by
    change ‖piLpToLpEuclideanCLM μ u‖ = ‖u‖
    have hsq : ‖piLpToLpEuclideanCLM μ u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hint (i : Fin N) : Integrable (fun z ↦ ‖u i z‖ ^ 2) μ :=
        (Lp.memLp (u i)).norm.integrable_sq
      rw [← Lp.integral_norm_sq_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
      simp_rw [← Lp.integral_norm_sq_eq_norm_sq (u _)]
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
      refine integral_congr_ae ?_
      filter_upwards [ae_piLpToLpEuclideanCLM u] with z hz
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Almost-everywhere component evaluation of `piLp2LpEquivLpEuclidean μ u`. -/
theorem piLp2LpEquivLpEuclidean_coeFn (u : PiLp 2 (fun _ : Fin N ↦ Lp ℝ 2 μ)) :
    ∀ᵐ z ∂μ, ∀ i : Fin N, piLp2LpEquivLpEuclidean μ u z i = u i z :=
  ae_piLpToLpEuclideanCLM u

/-- Almost-everywhere component evaluation of `(piLp2LpEquivLpEuclidean μ).symm w`. -/
theorem piLp2LpEquivLpEuclidean_symm_coeFn (w : Lp (EuclideanSpace ℝ (Fin N)) 2 μ) (i : Fin N) :
    ((piLp2LpEquivLpEuclidean μ).symm w i : α → ℝ) =ᵐ[μ] fun z ↦ w z i :=
  (eucProjCLM i).coeFn_compLpL w

end EuclideanLpBridge

end Papers.arxiv_2311_15552
