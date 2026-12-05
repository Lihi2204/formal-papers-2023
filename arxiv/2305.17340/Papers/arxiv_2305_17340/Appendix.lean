module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2305_17340.Defs

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Appendix A: Arrow–Hurwicz Correspondence and Proximity Mappings (`arXiv:2305.17340`)

This module formalizes Appendix A of Hui Ouyang's *Alternating Proximity Mapping Method for
Convex-Concave Saddle-Point Problems* (`arXiv:2305.17340`), relating the Arrow–Hurwicz method to
primal-dual proximal-point steps via gradient identities and Hilbert metric projections.

## Main declarations

* `Papers.arxiv_2305_17340.fArrowHurwicz`, `Papers.arxiv_2305_17340.fArrowHurwicz_def`,
  `Papers.arxiv_2305_17340.fArrowHurwicz_apply`: special convex-concave objective
  `⟪x, A y⟫ + (lam / 2) * ‖x - z‖^2`.
* `Papers.arxiv_2305_17340.gradient_fArrowHurwicz_fst`,
  `Papers.arxiv_2305_17340.gradient_fArrowHurwicz_snd`,
  `Papers.arxiv_2305_17340.fArrowHurwicz_sub_snd_eq_inner_gradient`,
  `Papers.arxiv_2305_17340.gradient_fArrowHurwicz_fst_sub_eq`.
* `Papers.arxiv_2305_17340.eq_proximalOp_fArrowHurwicz_fst_iff`,
  `Papers.arxiv_2305_17340.isMinOn_fArrowHurwicz_fst_iff_eq_hilbertProjection`,
  `Papers.arxiv_2305_17340.isMaxOn_fArrowHurwicz_snd_iff_eq_hilbertProjection`,
  `Papers.arxiv_2305_17340.eq_proximalOp_neg_fArrowHurwicz_snd_iff_eq_hilbertProjection`,
  `Papers.arxiv_2305_17340.eq_proximalOp_neg_mul_fArrowHurwicz_snd_iff_eq_hilbertProjection`:
  explicit proximal-point and projected-gradient update equivalences for Arrow–Hurwicz.
* `Papers.arxiv_2305_17340.lemma_pmsm_hilbert`,
  `Papers.arxiv_2305_17340.lemma_pmsm_convex_of_inner`,
  `Papers.arxiv_2305_17340.lemma_pmsm_convex`: general equivalences
  between proximity mappings and projected-gradient steps.
* `Papers.arxiv_2305_17340.example_pmsm_hilbert`,
  `Papers.arxiv_2305_17340.example_pmsm_convex`,
  `Papers.arxiv_2305_17340.appendix_nonvacuity_witness`: concrete quadratic/linear examples
  and joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `ccspp_proximity.tex` (Appendix A, lines 2733–2895): `\label{eq:nablax}`, and inline examples.

## Formalization Notes

* `\label{lemma:pmsm}` (`ccspp_proximity.tex:2811`): as in `\label{fact:proxsubdiff}`, the source
  writes `ℝ ∪ {-∞}` in place of `ℝ ∪ {+∞}`; since `g` is convex and differentiable, we formalize
  it as `g : H → ℝ`.
* `\label{lemma:pmsm:H}` (`ccspp_proximity.tex:2825-2841`): implicitly assumes `H` is nontrivial
  so that `x ≠ xBar` exists and convexity gives `0 ≤ lam`, ensuring `1 + α * lam > 0`.
* Inline example in `\label{lemma:pmsm:C}` (`ccspp_proximity.tex:2846-2849`): writes `z ∈ H` in
  `‖y - z‖^2` with `y ∈ K`; `z` must lie in `K` (matching `fArrowHurwicz`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

/-! ### Arrow–Hurwicz objective, convexity, and gradient identities -/

section ArrowHurwiczObjective

/-- Special convex-concave objective `⟪x, A y⟫ + (lam / 2) * ‖x - z‖^2` on `H₁ × H₂`. -/
noncomputable def fArrowHurwicz {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (x : H₁) (y : H₂) : ℝ :=
  ⟪x, A y⟫_ℝ + lam / 2 * ‖x - z‖ ^ 2

/-- Definitional unfolding of `fArrowHurwicz`. -/
theorem fArrowHurwicz_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) :
    fArrowHurwicz A z lam = fun x y ↦ ⟪x, A y⟫_ℝ + lam / 2 * ‖x - z‖ ^ 2 :=
  (rfl)

/-- Pointwise evaluation formula for `fArrowHurwicz`. -/
@[simp, grind =]
theorem fArrowHurwicz_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (x : H₁) (y : H₂) :
    fArrowHurwicz A z lam x y = ⟪x, A y⟫_ℝ + lam / 2 * ‖x - z‖ ^ 2 :=
  (rfl)

private lemma convexOn_norm_sq_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (z : H) : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x - z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖a • x + b • y - z‖ ≤ a * ‖x - z‖ + b * ‖y - z‖ := by
    rw [hsub]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 - (a * ‖x - z‖ + b * ‖y - z‖) ^ 2 =
      a * b * (‖x - z‖ - ‖y - z‖) ^ 2 := by
    linear_combination (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) * hab.symm
  nlinarith [sq_nonneg (‖x - z‖ - ‖y - z‖), mul_nonneg ha hb]

/-- For `0 ≤ lam`, `x ↦ fArrowHurwicz A z lam x yBar` is convex on `Set.univ`. -/
theorem convexOn_fArrowHurwicz_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) {lam : ℝ} (hlam : 0 ≤ lam) (yBar : H₂) :
    ConvexOn ℝ Set.univ (fun x ↦ fArrowHurwicz A z lam x yBar) := by
  have hlin : ConvexOn ℝ Set.univ (fun x : H₁ ↦ ⟪x, A yBar⟫_ℝ) :=
    ((innerSL ℝ (A yBar)).toLinearMap.convexOn convex_univ).congr fun x _ ↦ by
      simp [real_inner_comm]
  have hquad : ConvexOn ℝ Set.univ (fun x : H₁ ↦ lam / 2 * ‖x - z‖ ^ 2) :=
    (convexOn_norm_sq_sub z).smul (div_nonneg hlam zero_le_two)
  exact (hlin.add hquad).congr fun x _ ↦ (fArrowHurwicz_apply A z lam x yBar).symm

/-- For fixed `xBar`, `y ↦ fArrowHurwicz A z lam xBar y` is convex on `Set.univ`. -/
theorem convexOn_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) :
    ConvexOn ℝ Set.univ (fun y ↦ fArrowHurwicz A z lam xBar y) := by
  let L : H₂ →ₗ[ℝ] ℝ := (innerSL ℝ xBar).toLinearMap.comp A.toLinearMap
  exact ((L.convexOn convex_univ).add_const (lam / 2 * ‖xBar - z‖ ^ 2)).congr fun y _ ↦
    (fArrowHurwicz_apply A z lam xBar y).symm

/-- For fixed `xBar`, `y ↦ fArrowHurwicz A z lam xBar y` is concave on `Set.univ`. -/
theorem concaveOn_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) :
    ConcaveOn ℝ Set.univ (fun y ↦ fArrowHurwicz A z lam xBar y) := by
  let L : H₂ →ₗ[ℝ] ℝ := (innerSL ℝ xBar).toLinearMap.comp A.toLinearMap
  exact ((L.concaveOn convex_univ).add_const (lam / 2 * ‖xBar - z‖ ^ 2)).congr fun y _ ↦
    (fArrowHurwicz_apply A z lam xBar y).symm

/-- For fixed `xBar`, `y ↦ -fArrowHurwicz A z lam xBar y` is convex on `Set.univ`. -/
theorem convexOn_neg_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) :
    ConvexOn ℝ Set.univ (fun y ↦ -fArrowHurwicz A z lam xBar y) := by
  let L : H₂ →ₗ[ℝ] ℝ := (innerSL ℝ (-xBar)).toLinearMap.comp A.toLinearMap
  refine ((L.convexOn convex_univ).add_const (-(lam / 2 * ‖xBar - z‖ ^ 2))).congr fun y _ ↦ ?_
  change ⟪-xBar, A y⟫_ℝ + -(lam / 2 * ‖xBar - z‖ ^ 2) = -fArrowHurwicz A z lam xBar y
  rw [fArrowHurwicz_apply, inner_neg_left]
  ring

private lemma hasGradientAt_inner_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v x : H) :
    HasGradientAt (fun y : H ↦ ⟪y, v⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : H ↦ ⟪y, v⟫_ℝ) = innerSL ℝ v := by
    ext y
    simp [real_inner_comm]
  rw [hfun]
  exact (innerSL ℝ v).hasFDerivAt.congr_fderiv <| by
    ext w
    simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_inner_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v x : H) :
    HasGradientAt (fun y : H ↦ ⟪v, y⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ v).hasFDerivAt.congr_fderiv <| by
    ext w
    simp [InnerProductSpace.toDual_apply_apply]

/-- First-argument Fréchet gradient statement for `fArrowHurwicz`. -/
theorem hasGradientAt_fArrowHurwicz_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (yBar : H₂) :
    HasGradientAt (fun x ↦ fArrowHurwicz A z lam x yBar) (A yBar + lam • (xBar - z)) xBar := by
  have h1 : HasFDerivAt (fun x : H₁ ↦ ⟪x, A yBar⟫_ℝ)
      (InnerProductSpace.toDual ℝ H₁ (A yBar)) xBar :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_right (A yBar) xBar)
  have h2 : HasFDerivAt (fun x : H₁ ↦ lam / 2 * ‖x - z‖ ^ 2)
      ((lam / 2) • InnerProductSpace.toDual ℝ H₁ ((2 : ℝ) • (xBar - z))) xBar :=
    (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub z xBar)).const_mul
      (lam / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- First-argument differentiability at a point for `fArrowHurwicz`. -/
theorem differentiableAt_fArrowHurwicz_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (yBar : H₂) :
    DifferentiableAt ℝ (fun x ↦ fArrowHurwicz A z lam x yBar) xBar :=
  (hasGradientAt_fArrowHurwicz_fst A z lam xBar yBar).differentiableAt

/-- Global differentiability of `x ↦ fArrowHurwicz A z lam x yBar`. -/
theorem differentiable_fArrowHurwicz_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (yBar : H₂) :
    Differentiable ℝ (fun x ↦ fArrowHurwicz A z lam x yBar) :=
  fun x ↦ differentiableAt_fArrowHurwicz_fst A z lam x yBar

/-- Continuity of `x ↦ fArrowHurwicz A z lam x yBar`. -/
theorem continuous_fArrowHurwicz_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (yBar : H₂) :
    Continuous (fun x ↦ fArrowHurwicz A z lam x yBar) :=
  (differentiable_fArrowHurwicz_fst A z lam yBar).continuous

/-- First-argument gradient formula for `fArrowHurwicz`. -/
theorem gradient_fArrowHurwicz_fst {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (yBar : H₂) :
    gradient (fun x ↦ fArrowHurwicz A z lam x yBar) xBar = A yBar + lam • (xBar - z) :=
  (hasGradientAt_fArrowHurwicz_fst A z lam xBar yBar).gradient

/-- Second-argument Fréchet gradient statement for `fArrowHurwicz`. -/
theorem hasGradientAt_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (yBar : H₂) :
    HasGradientAt (fun y ↦ fArrowHurwicz A z lam xBar y) (A.adjoint xBar) yBar := by
  have hlin : (fun y : H₂ ↦ ⟪xBar, A y⟫_ℝ) = fun y ↦ ⟪A.adjoint xBar, y⟫_ℝ := by
    ext y
    exact (A.adjoint_inner_left y xBar).symm
  have h1 : HasFDerivAt (fun y : H₂ ↦ ⟪xBar, A y⟫_ℝ)
      (InnerProductSpace.toDual ℝ H₂ (A.adjoint xBar)) yBar := by
    rw [hlin]
    exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_left (A.adjoint xBar) yBar)
  exact hasGradientAt_iff_hasFDerivAt.mpr (h1.add_const (lam / 2 * ‖xBar - z‖ ^ 2))

/-- Second-argument differentiability at a point for `fArrowHurwicz`. -/
theorem differentiableAt_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (yBar : H₂) :
    DifferentiableAt ℝ (fun y ↦ fArrowHurwicz A z lam xBar y) yBar :=
  (hasGradientAt_fArrowHurwicz_snd A z lam xBar yBar).differentiableAt

/-- Global differentiability of `y ↦ fArrowHurwicz A z lam xBar y`. -/
theorem differentiable_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) :
    Differentiable ℝ (fun y ↦ fArrowHurwicz A z lam xBar y) :=
  fun y ↦ differentiableAt_fArrowHurwicz_snd A z lam xBar y

/-- Continuity of `y ↦ fArrowHurwicz A z lam xBar y`. -/
theorem continuous_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) :
    Continuous (fun y ↦ fArrowHurwicz A z lam xBar y) :=
  (differentiable_fArrowHurwicz_snd A z lam xBar).continuous

/-- Second-argument gradient formula for `fArrowHurwicz`. -/
theorem gradient_fArrowHurwicz_snd {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (yBar : H₂) :
    gradient (fun y ↦ fArrowHurwicz A z lam xBar y) yBar = A.adjoint xBar :=
  (hasGradientAt_fArrowHurwicz_snd A z lam xBar yBar).gradient

/-- Difference of `fArrowHurwicz` in the second argument cancels the quadratic term. -/
theorem fArrowHurwicz_sub_snd_eq_sub_inner {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (y yBar : H₂) :
    fArrowHurwicz A z lam xBar y - fArrowHurwicz A z lam xBar yBar =
      ⟪xBar, A y⟫_ℝ - ⟪xBar, A yBar⟫_ℝ := by
  simp only [fArrowHurwicz_apply]
  ring

/-- Difference of `fArrowHurwicz` in the second argument as an adjoint inner product. -/
theorem fArrowHurwicz_sub_snd_eq_inner_adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (y yBar : H₂) :
    fArrowHurwicz A z lam xBar y - fArrowHurwicz A z lam xBar yBar =
      ⟪A.adjoint xBar, y - yBar⟫_ℝ := by
  rw [fArrowHurwicz_sub_snd_eq_sub_inner, ← A.adjoint_inner_left y xBar,
    ← A.adjoint_inner_left yBar xBar, inner_sub_right]

/-- Difference of `fArrowHurwicz` in the second argument equals the inner product against the
second-argument gradient at any reference point `w`. -/
theorem fArrowHurwicz_sub_snd_eq_inner_gradient {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (xBar : H₁) (y yBar w : H₂) :
    fArrowHurwicz A z lam xBar y - fArrowHurwicz A z lam xBar yBar =
      ⟪gradient (fun u ↦ fArrowHurwicz A z lam xBar u) w, y - yBar⟫_ℝ := by
  rw [gradient_fArrowHurwicz_snd, fArrowHurwicz_sub_snd_eq_inner_adjoint]

/-- Difference of first-argument gradients of `fArrowHurwicz` is `lam • (x - xBar)`. -/
theorem gradient_fArrowHurwicz_fst_sub_eq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) (x xBar : H₁) (w : H₂) :
    gradient (fun u ↦ fArrowHurwicz A z lam u w) x -
        gradient (fun u ↦ fArrowHurwicz A z lam u w) xBar =
      lam • (x - xBar) := by
  rw [gradient_fArrowHurwicz_fst, gradient_fArrowHurwicz_fst]
  calc A w + lam • (x - z) - (A w + lam • (xBar - z))
      = lam • (x - z) - lam • (xBar - z) := by abel
    _ = lam • ((x - z) - (xBar - z)) := (smul_sub lam (x - z) (xBar - z)).symm
    _ = lam • (x - xBar) := by congr 1; abel

end ArrowHurwiczObjective

/-! ### Proximal vs projected-gradient equivalences for Arrow–Hurwicz -/

section ArrowHurwiczEquivalences

private lemma constrainedReal_univ_eq {H : Type*} (u : H → ℝ) :
    constrainedReal (Set.univ : Set H) u = fun x ↦ (u x : EReal) := by
  funext x
  exact constrainedReal_of_mem u (Set.mem_univ x)

private lemma inner_inv_smul_add_le_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {β : ℝ} (hβ : 0 < β) (a b : H) (d e : ℝ) :
    ⟪β⁻¹ • a, b⟫_ℝ + d ≤ e ↔ ⟪a, b⟫_ℝ ≤ β * (e - d) := by
  rw [real_inner_smul_left]
  constructor <;> intro h
  · have := mul_le_mul_of_nonneg_left h hβ.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at this
    linarith
  · have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at this
    linarith

private lemma eq_proximalOp_univ_iff_sub_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) {α lam : ℝ} (hα : 0 < α) (hpos : 0 < 1 + α * lam)
    (xBar p : H) (hgrad : gradient g p - gradient g xBar = lam • (p - xBar)) :
    p = VariationalAnalysis.proximalOp (fun x ↦ (g x : EReal)) ⟨α, hα.le⟩ xBar ↔
      p = xBar - (α / (1 + α * lam)) • gradient g xBar := by
  let φ : H → EReal := fun x ↦ (g x : EReal)
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  have hτ : 0 < τ := hα
  have hreg := constrainedReal_regularity (Set.univ_nonempty (α := H)) isClosed_univ hg_conv
    hg_diff.continuous.continuousOn.lowerSemicontinuousOn
  rw [constrainedReal_univ_eq] at hreg
  obtain ⟨hprop, hepi, hlsc⟩ := hreg
  change p = VariationalAnalysis.proximalOp φ τ xBar ↔ _
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hepi hlsc hτ]
  have hsub_iff : (τ : ℝ)⁻¹ • (xBar - p) ∈ TauCeti.subdifferential (innerₗ H) φ p ↔
      (τ : ℝ)⁻¹ • (xBar - p) = gradient g p := by
    constructor
    · intro hmem
      have hdom : ∀ᶠ x' in 𝓝 p, φ x' ≠ ⊤ :=
        Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
      have hd : DifferentiableAt ℝ (fun x' ↦ (φ x').toReal) p := by
        simpa only [φ, EReal.toReal_coe] using hg_diff p
      have hge := TauCeti.gradient_toReal_eq_of_mem_subdifferential hmem hdom hd
      simpa only [φ, EReal.toReal_coe] using hge.symm
    · intro heq
      have hd : DifferentiableAt ℝ (fun x' ↦ (φ x').toReal) p := by
        simpa only [φ, EReal.toReal_coe] using hg_diff p
      have hmem := TauCeti.gradient_toReal_mem_subdifferential hepi
        (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hd
      simp only [EReal.toReal_coe] at hmem
      rwa [heq]
  rw [hsub_iff]
  change α⁻¹ • (xBar - p) = gradient g p ↔ _
  have hmul : α⁻¹ • (xBar - p) = gradient g p ↔ xBar - p = α • gradient g p := by
    constructor
    · intro h
      calc xBar - p = α • (α⁻¹ • (xBar - p)) := by
            rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
        _ = α • gradient g p := by rw [h]
    · intro h
      calc α⁻¹ • (xBar - p) = α⁻¹ • (α • gradient g p) := by rw [h]
        _ = gradient g p := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hgp : gradient g p = gradient g xBar + lam • (p - xBar) := by
    rw [← hgrad]
    abel
  have hlin : xBar - p = α • (gradient g xBar + lam • (p - xBar)) ↔
      (1 + α * lam) • p = (1 + α * lam) • xBar - α • gradient g xBar := by
    have hid : (xBar - p) - α • (gradient g xBar + lam • (p - xBar)) =
        ((1 + α * lam) • xBar - α • gradient g xBar) - (1 + α * lam) • p := by
      rw [add_smul, one_smul, add_smul, one_smul, smul_add, smul_smul, smul_sub]
      abel
    rw [← sub_eq_zero, hid, sub_eq_zero, eq_comm]
  have hdiv : (1 + α * lam) • p = (1 + α * lam) • xBar - α • gradient g xBar ↔
      p = xBar - (α / (1 + α * lam)) • gradient g xBar := by
    constructor
    · intro h
      calc p = (1 + α * lam)⁻¹ • ((1 + α * lam) • p) := by
            rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        _ = (1 + α * lam)⁻¹ • ((1 + α * lam) • xBar - α • gradient g xBar) := by rw [h]
        _ = xBar - (α / (1 + α * lam)) • gradient g xBar := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_smul,
              div_eq_inv_mul]
    · intro h
      calc (1 + α * lam) • p
          = (1 + α * lam) • (xBar - (α / (1 + α * lam)) • gradient g xBar) := by rw [h]
        _ = (1 + α * lam) • xBar - α • gradient g xBar := by
            rw [smul_sub, smul_smul, mul_div_cancel₀ _ hpos.ne']
  rw [hmul, hgp, hlin, hdiv]

private lemma isMinOn_univ_iff_eq_proximalOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : H → ℝ} (hu_conv : ConvexOn ℝ Set.univ u)
    (hu_lsc : LowerSemicontinuousOn u Set.univ) {α : ℝ} (hα : 0 < α) (xBar p : H) :
    IsMinOn (fun x ↦ u x + ‖x - xBar‖ ^ 2 / (2 * α)) Set.univ p ↔
      p = VariationalAnalysis.proximalOp (fun x ↦ (u x : EReal)) ⟨α, hα.le⟩ xBar := by
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  have hτ : 0 < τ := hα
  have h := eq_proximalOp_constrainedReal_iff_isMinOn (Set.univ_nonempty (α := H))
    isClosed_univ hu_conv hu_lsc hτ xBar p
  have hcoe : (τ : ℝ) = α := rfl
  rw [constrainedReal_univ_eq, hcoe] at h
  simpa only [Set.mem_univ, true_and] using h.symm

/-- Explicit primal proximal update equivalence for the Arrow–Hurwicz objective (`x^{k+1}`). -/
theorem eq_proximalOp_fArrowHurwicz_fst_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) (xCurr xNext : H₁) (yNext : H₂) :
    xNext = VariationalAnalysis.proximalOp
        (fun x ↦ (fArrowHurwicz A z lam x yNext : EReal)) ⟨α, hα.le⟩ xCurr ↔
      xNext = xCurr - (α / (1 + α * lam)) •
        gradient (fun x ↦ fArrowHurwicz A z lam x yNext) xCurr := by
  have hpos : 0 < 1 + α * lam := by nlinarith
  exact eq_proximalOp_univ_iff_sub_smul
    (convexOn_fArrowHurwicz_fst A z hlam.le yNext)
    (differentiable_fArrowHurwicz_fst A z lam yNext) hα hpos xCurr xNext
    (gradient_fArrowHurwicz_fst_sub_eq A z lam xNext xCurr yNext)

/-- Explicit primal `IsMinOn` vs `GameTheory.hilbertProjection` equivalence for
`fArrowHurwicz`. -/
theorem isMinOn_fArrowHurwicz_fst_iff_eq_hilbertProjection {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (xCurr xNext : H₁) (yNext : H₂) :
    IsMinOn (fun x ↦ fArrowHurwicz A z lam x yNext + ‖x - xCurr‖ ^ 2 / (2 * α))
        Set.univ xNext ↔
      xNext = GameTheory.hilbertProjection Set.univ Set.univ_nonempty
        (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ
        (xCurr - (α / (1 + α * lam)) •
          gradient (fun x ↦ fArrowHurwicz A z lam x yNext) xCurr) := by
  rw [isMinOn_univ_iff_eq_proximalOp (convexOn_fArrowHurwicz_fst A z hlam.le yNext)
    (continuous_fArrowHurwicz_fst A z lam yNext).continuousOn.lowerSemicontinuousOn hα,
    eq_proximalOp_fArrowHurwicz_fst_iff A z hlam hα xCurr xNext yNext,
    GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]

/-- Dual `IsMaxOn` update equals the scaled `IsMinOn` update on `Y`. -/
theorem isMaxOn_fArrowHurwicz_snd_iff_isMinOn_neg_mul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) {β : ℝ} (hβ : 0 < β)
    (Y : Set H₂) (xCurr : H₁) (yCurr yNext : H₂) :
    IsMaxOn (fun y ↦ fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / (2 * β)) Y yNext ↔
      IsMinOn (fun y ↦ -(β * fArrowHurwicz A z lam xCurr y) + ‖y - yCurr‖ ^ 2 / 2) Y yNext := by
  simp only [isMaxOn_iff, isMinOn_iff]
  refine forall₂_congr fun y _ ↦ ?_
  have h1 : fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / (2 * β) ≤
      fArrowHurwicz A z lam xCurr yNext - ‖yNext - yCurr‖ ^ 2 / (2 * β) ↔
      β * (fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / (2 * β)) ≤
        β * (fArrowHurwicz A z lam xCurr yNext - ‖yNext - yCurr‖ ^ 2 / (2 * β)) :=
    (mul_le_mul_iff_of_pos_left hβ).symm
  have hL : β * (fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / (2 * β)) =
      β * fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / 2 := by
    field_simp [hβ.ne']
  have hR : β * (fArrowHurwicz A z lam xCurr yNext - ‖yNext - yCurr‖ ^ 2 / (2 * β)) =
      β * fArrowHurwicz A z lam xCurr yNext - ‖yNext - yCurr‖ ^ 2 / 2 := by
    field_simp [hβ.ne']
  rw [h1, hL, hR]
  constructor <;> intro h <;> linarith

/-- Explicit dual `proximalOp` vs `GameTheory.hilbertProjection` equivalence for
`fArrowHurwicz`. -/
theorem eq_proximalOp_neg_fArrowHurwicz_snd_iff_eq_hilbertProjection {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) {β : ℝ} (hβ : 0 < β) {Y : Set H₂}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (xCurr : H₁) (yCurr yNext : H₂) :
    yNext = VariationalAnalysis.proximalOp
        (constrainedReal Y (fun y ↦ -fArrowHurwicz A z lam xCurr y)) ⟨β, hβ.le⟩ yCurr ↔
      yNext = GameTheory.hilbertProjection Y hY_ne hY_closed.isComplete hY_conv
        (yCurr + β • gradient (fun y ↦ fArrowHurwicz A z lam xCurr y) yCurr) := by
  have hconv : ConvexOn ℝ Y (fun y ↦ -fArrowHurwicz A z lam xCurr y) :=
    (convexOn_neg_fArrowHurwicz_snd A z lam xCurr).subset (Set.subset_univ Y) hY_conv
  have hlsc : LowerSemicontinuousOn (fun y ↦ -fArrowHurwicz A z lam xCurr y) Y :=
    (continuous_fArrowHurwicz_snd A z lam xCurr).neg.continuousOn.lowerSemicontinuousOn
  let τ : ℝ≥0 := ⟨β, hβ.le⟩
  have hτ : 0 < τ := hβ
  have hcoe : (τ : ℝ) = β := rfl
  change yNext = VariationalAnalysis.proximalOp
      (constrainedReal Y (fun y ↦ -fArrowHurwicz A z lam xCurr y)) τ yCurr ↔ _
  rw [eq_proximalOp_constrainedReal_iff hY_ne hY_closed hconv hlsc hτ yCurr yNext,
    GameTheory.eq_hilbertProjection_iff hY_ne hY_closed.isComplete hY_conv, hcoe]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_inv_smul_add_le_iff hβ]
  have hsub : -fArrowHurwicz A z lam xCurr y - -fArrowHurwicz A z lam xCurr yNext =
      fArrowHurwicz A z lam xCurr yNext - fArrowHurwicz A z lam xCurr y := by ring
  rw [hsub, fArrowHurwicz_sub_snd_eq_inner_gradient A z lam xCurr yNext y yCurr]
  have hneg : yNext - y = -(y - yNext) := by abel
  have hadd : yCurr + β • gradient (fun u ↦ fArrowHurwicz A z lam xCurr u) yCurr - yNext =
      (yCurr - yNext) + β • gradient (fun u ↦ fArrowHurwicz A z lam xCurr u) yCurr := by abel
  rw [hneg, inner_neg_right, hadd, inner_add_left, real_inner_smul_left]
  constructor <;> intro h <;> linarith

/-- Explicit dual `IsMaxOn` vs `GameTheory.hilbertProjection` equivalence for `fArrowHurwicz`. -/
theorem isMaxOn_fArrowHurwicz_snd_iff_eq_hilbertProjection {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) {β : ℝ} (hβ : 0 < β) {Y : Set H₂}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (xCurr : H₁) (yCurr yNext : H₂) :
    (yNext ∈ Y ∧ IsMaxOn (fun y ↦ fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / (2 * β))
        Y yNext) ↔
      yNext = GameTheory.hilbertProjection Y hY_ne hY_closed.isComplete hY_conv
        (yCurr + β • gradient (fun y ↦ fArrowHurwicz A z lam xCurr y) yCurr) := by
  have hconv : ConvexOn ℝ Y (fun y ↦ -fArrowHurwicz A z lam xCurr y) :=
    (convexOn_neg_fArrowHurwicz_snd A z lam xCurr).subset (Set.subset_univ Y) hY_conv
  have hlsc : LowerSemicontinuousOn (fun y ↦ -fArrowHurwicz A z lam xCurr y) Y :=
    (continuous_fArrowHurwicz_snd A z lam xCurr).neg.continuousOn.lowerSemicontinuousOn
  have hmin : IsMaxOn (fun y ↦ fArrowHurwicz A z lam xCurr y - ‖y - yCurr‖ ^ 2 / (2 * β))
      Y yNext ↔
      IsMinOn (fun y ↦ -fArrowHurwicz A z lam xCurr y + ‖y - yCurr‖ ^ 2 / (2 * β)) Y yNext := by
    simp only [isMaxOn_iff, isMinOn_iff]
    refine forall₂_congr fun y _ ↦ ?_
    constructor <;> intro h <;> linarith
  let τ : ℝ≥0 := ⟨β, hβ.le⟩
  have hτ : 0 < τ := hβ
  have h0 := eq_proximalOp_constrainedReal_iff_isMinOn hY_ne hY_closed hconv hlsc hτ yCurr yNext
  have hcoe : (τ : ℝ) = β := rfl
  rw [hcoe] at h0
  rw [and_congr_right (fun _ ↦ hmin), ← h0]
  exact eq_proximalOp_neg_fArrowHurwicz_snd_iff_eq_hilbertProjection A z lam hβ hY_ne hY_closed
    hY_conv xCurr yCurr yNext

/-- Scaled dual `proximalOp` vs `GameTheory.hilbertProjection` equivalence for `fArrowHurwicz`. -/
theorem eq_proximalOp_neg_mul_fArrowHurwicz_snd_iff_eq_hilbertProjection {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (z : H₁) (lam : ℝ) {β : ℝ} (hβ : 0 < β) {Y : Set H₂}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (xCurr : H₁) (yCurr yNext : H₂) :
    yNext = VariationalAnalysis.proximalOp
        (constrainedReal Y (fun y ↦ -(β * fArrowHurwicz A z lam xCurr y))) 1 yCurr ↔
      yNext = GameTheory.hilbertProjection Y hY_ne hY_closed.isComplete hY_conv
        (yCurr + β • gradient (fun y ↦ fArrowHurwicz A z lam xCurr y) yCurr) := by
  have hconv : ConvexOn ℝ Y (fun y ↦ -(β * fArrowHurwicz A z lam xCurr y)) :=
    ((convexOn_neg_fArrowHurwicz_snd A z lam xCurr).smul hβ.le).congr
      (fun y _ ↦ by simp [smul_eq_mul]; ring) |>.subset (Set.subset_univ Y) hY_conv
  have hlsc : LowerSemicontinuousOn (fun y ↦ -(β * fArrowHurwicz A z lam xCurr y)) Y :=
    ((continuous_const.mul (continuous_fArrowHurwicz_snd A z lam xCurr)).neg).continuousOn
      |>.lowerSemicontinuousOn
  rw [eq_proximalOp_constrainedReal_iff_isMinOn hY_ne hY_closed hconv hlsc one_pos yCurr yNext]
  simp only [NNReal.coe_one, mul_one]
  rw [and_congr_right (fun _ ↦
    (isMaxOn_fArrowHurwicz_snd_iff_isMinOn_neg_mul A z lam hβ Y xCurr yCurr yNext).symm)]
  exact isMaxOn_fArrowHurwicz_snd_iff_eq_hilbertProjection A z lam hβ hY_ne hY_closed hY_conv
    xCurr yCurr yNext

end ArrowHurwiczEquivalences

/-! ### Proximity mapping vs projected-gradient equivalences -/

section LemmaPMSM

/-- Unconstrained proximity-mapping vs gradient-step equivalence on a nontrivial real Hilbert
space. If `g` is convex and differentiable with
`gradient g x - gradient g xBar = lam • (x - xBar)` for all `x`, then `0 ≤ lam`,
`0 < 1 + α * lam`, and `prox_{α g}(xBar) = p` iff
`p = xBar - (α / (1 + α * lam)) • gradient g xBar`. -/
theorem lemma_pmsm_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) {α : ℝ} (hα : 0 < α) (xBar p : H) {lam : ℝ}
    (hgrad : ∀ x : H, gradient g x - gradient g xBar = lam • (x - xBar)) :
    0 ≤ lam ∧ 0 < 1 + α * lam ∧
      (p = VariationalAnalysis.proximalOp (fun x ↦ (g x : EReal)) ⟨α, hα.le⟩ xBar ↔
        p = xBar - (α / (1 + α * lam)) • gradient g xBar) ∧
      (IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) Set.univ p ↔
        p = GameTheory.hilbertProjection Set.univ Set.univ_nonempty
          (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ
          (xBar - (α / (1 + α * lam)) • gradient g xBar)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne xBar
  have h1 : inner ℝ (gradient g xBar) (x₀ - xBar) ≤ g x₀ - g xBar :=
    hg_conv.inner_gradient_sub_le (hg_diff xBar) x₀
  have h2 : inner ℝ (gradient g x₀) (xBar - x₀) ≤ g xBar - g x₀ :=
    hg_conv.inner_gradient_sub_le (hg_diff x₀) xBar
  have hneg : xBar - x₀ = -(x₀ - xBar) := by abel
  rw [hneg, inner_neg_right] at h2
  have hmono : 0 ≤ inner ℝ (gradient g x₀ - gradient g xBar) (x₀ - xBar) := by
    rw [inner_sub_left]
    linarith
  rw [hgrad x₀, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
  have hnorm_pos : 0 < ‖x₀ - xBar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx₀)
  have hlam : 0 ≤ lam := nonneg_of_mul_nonneg_left hmono hnorm_pos
  have hpos : 0 < 1 + α * lam := by nlinarith
  have heq : p = VariationalAnalysis.proximalOp (fun x ↦ (g x : EReal)) ⟨α, hα.le⟩ xBar ↔
      p = xBar - (α / (1 + α * lam)) • gradient g xBar :=
    eq_proximalOp_univ_iff_sub_smul hg_conv hg_diff hα hpos xBar p (hgrad p)
  have hmin : IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) Set.univ p ↔
      p = GameTheory.hilbertProjection Set.univ Set.univ_nonempty
        (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ
        (xBar - (α / (1 + α * lam)) • gradient g xBar) := by
    rw [isMinOn_univ_iff_eq_proximalOp hg_conv
      hg_diff.continuous.continuousOn.lowerSemicontinuousOn hα, heq,
      GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
  exact ⟨hlam, hpos, heq, hmin⟩

/-- Constrained proximity-mapping vs Hilbert-projection equivalence for a `C`-convex lower
semicontinuous function `g` satisfying `g x - g p = ⟪v, x - p⟫` on `C`. -/
theorem lemma_pmsm_convex_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {g : H → ℝ} (hg_conv : ConvexOn ℝ C g)
    (hg_lsc : LowerSemicontinuousOn g C) {α : ℝ} (hα : 0 < α) (xBar p v : H)
    (haff : ∀ x ∈ C, g x - g p = ⟪v, x - p⟫_ℝ) :
    (p = VariationalAnalysis.proximalOp (constrainedReal C g) ⟨α, hα.le⟩ xBar ↔
        p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv (xBar - α • v)) ∧
      (p ∈ C ∧ IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) C p ↔
        p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
          (xBar - α • v)) := by
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  have hτ : 0 < τ := hα
  have heq : p = VariationalAnalysis.proximalOp (constrainedReal C g) τ xBar ↔
      p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv (xBar - α • v) := by
    rw [eq_proximalOp_constrainedReal_iff hC_ne hC_closed hg_conv hg_lsc hτ xBar p,
      GameTheory.eq_hilbertProjection_iff hC_ne hC_closed.isComplete hC_conv]
    refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
    have hcoe : (τ : ℝ) = α := rfl
    rw [hcoe, inner_inv_smul_add_le_iff hα, haff x hx]
    have hsub : xBar - α • v - p = (xBar - p) - α • v := by abel
    rw [hsub]
    conv_rhs => rw [inner_sub_left, real_inner_smul_left]
    constructor <;> intro h <;> linarith
  have hmin : p ∈ C ∧ IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) C p ↔
      p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv (xBar - α • v) := by
    have h0 := eq_proximalOp_constrainedReal_iff_isMinOn hC_ne hC_closed hg_conv hg_lsc hτ xBar p
    have hcoe : (τ : ℝ) = α := rfl
    rw [hcoe] at h0
    exact h0.symm.trans heq
  exact ⟨heq, hmin⟩

/-- Constrained proximity-mapping vs Hilbert-projection equivalence for a convex differentiable
function `g` satisfying `g x - g p = ⟪gradient g xBar, x - p⟫` on `C`. -/
theorem lemma_pmsm_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : Differentiable ℝ g) {α : ℝ} (hα : 0 < α) (xBar p : H)
    (haff : ∀ x ∈ C, g x - g p = ⟪gradient g xBar, x - p⟫_ℝ) :
    (p = VariationalAnalysis.proximalOp (constrainedReal C g) ⟨α, hα.le⟩ xBar ↔
        p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
          (xBar - α • gradient g xBar)) ∧
      (p ∈ C ∧ IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) C p ↔
        p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
          (xBar - α • gradient g xBar)) :=
  lemma_pmsm_convex_of_inner hC_ne hC_closed hC_conv (hg_conv.subset (Set.subset_univ C) hC_conv)
    hg_diff.continuous.continuousOn.lowerSemicontinuousOn hα xBar p (gradient g xBar) haff

end LemmaPMSM

/-! ### Inline examples and joint non-vacuity witness -/

section InlineExamplesAndWitness

/-- Inline quadratic example for the unconstrained proximity-mapping equivalence:
`g x = ⟪x, A y⟫ + (lam / 2) * ‖x - z‖^2` with `0 < lam`. -/
theorem example_pmsm_hilbert {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (A : K →L[ℝ] H) (y : K) (z : H) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (xBar p : H) :
    let g : H → ℝ := fun x ↦ ⟪x, A y⟫_ℝ + lam / 2 * ‖x - z‖ ^ 2
    ConvexOn ℝ Set.univ g ∧ Differentiable ℝ g ∧
      (∀ x : H, gradient g x = A y + lam • (x - z)) ∧
      (∀ x : H, gradient g x - gradient g xBar = lam • (x - xBar)) ∧
      (p = VariationalAnalysis.proximalOp (fun x ↦ (g x : EReal)) ⟨α, hα.le⟩ xBar ↔
        p = xBar - (α / (1 + α * lam)) • (A y + lam • (xBar - z))) ∧
      (IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) Set.univ p ↔
        p = GameTheory.hilbertProjection Set.univ Set.univ_nonempty
          (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ
          (xBar - (α / (1 + α * lam)) • (A y + lam • (xBar - z)))) := by
  intro g
  have hg_eq : g = fun x ↦ fArrowHurwicz A z lam x y := rfl
  have hg_conv : ConvexOn ℝ Set.univ g := by
    rw [hg_eq]
    exact convexOn_fArrowHurwicz_fst A z hlam.le y
  have hg_diff : Differentiable ℝ g := by
    rw [hg_eq]
    exact differentiable_fArrowHurwicz_fst A z lam y
  have hg_grad : ∀ x : H, gradient g x = A y + lam • (x - z) := by
    intro x
    rw [hg_eq]
    exact gradient_fArrowHurwicz_fst A z lam x y
  have hgrad_sub : ∀ x : H, gradient g x - gradient g xBar = lam • (x - xBar) := by
    intro x
    rw [hg_eq]
    exact gradient_fArrowHurwicz_fst_sub_eq A z lam x xBar y
  have hpmsm := lemma_pmsm_hilbert hg_conv hg_diff hα xBar p hgrad_sub
  rw [hg_grad xBar] at hpmsm
  exact ⟨hg_conv, hg_diff, hg_grad, hgrad_sub, hpmsm.2.2.1, hpmsm.2.2.2⟩

/-- Inline affine-plus-constant example for the constrained proximity-mapping equivalence:
`g x = ⟪y, A x⟫ + (lam / 2) * ‖y - z‖^2` on any nonempty closed convex set `C`. -/
theorem example_pmsm_convex {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : H →L[ℝ] K) (y z : K) (lam : ℝ) {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {α : ℝ} (hα : 0 < α) (xBar p : H) :
    let g : H → ℝ := fun x ↦ ⟪y, A x⟫_ℝ + lam / 2 * ‖y - z‖ ^ 2
    ConvexOn ℝ Set.univ g ∧ Differentiable ℝ g ∧
      (∀ x : H, gradient g x = A.adjoint y) ∧
      (∀ x ∈ C, g x - g p = ⟪gradient g xBar, x - p⟫_ℝ) ∧
      (p = VariationalAnalysis.proximalOp (constrainedReal C g) ⟨α, hα.le⟩ xBar ↔
        p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
          (xBar - α • A.adjoint y)) ∧
      (p ∈ C ∧ IsMinOn (fun x ↦ g x + ‖x - xBar‖ ^ 2 / (2 * α)) C p ↔
        p = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
          (xBar - α • A.adjoint y)) := by
  intro g
  have hg_eq : g = fun x ↦ fArrowHurwicz A z lam y x := rfl
  have hg_conv : ConvexOn ℝ Set.univ g := by
    rw [hg_eq]
    exact convexOn_fArrowHurwicz_snd A z lam y
  have hg_diff : Differentiable ℝ g := by
    rw [hg_eq]
    exact differentiable_fArrowHurwicz_snd A z lam y
  have hg_grad : ∀ x : H, gradient g x = A.adjoint y := by
    intro x
    rw [hg_eq]
    exact gradient_fArrowHurwicz_snd A z lam y x
  have haff : ∀ x ∈ C, g x - g p = ⟪gradient g xBar, x - p⟫_ℝ := by
    intro x _
    rw [hg_eq, fArrowHurwicz_sub_snd_eq_inner_gradient A z lam y x p xBar]
  have hpmsm := lemma_pmsm_convex hC_ne hC_closed hC_conv hg_conv hg_diff hα xBar p haff
  rw [hg_grad xBar] at hpmsm
  exact ⟨hg_conv, hg_diff, hg_grad, haff, hpmsm.1, hpmsm.2⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` realizing the Arrow–Hurwicz update
equivalences and both parts of the proximity-mapping lemma simultaneously with non-zero iterates
on the unit closed ball. -/
theorem appendix_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let C : Set E := Metric.closedBall 0 1
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let p₁ : E := (1 / 2 : ℝ) • e₀
    let p₂ : E := e₀
    ∃ (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C),
      p₁ = VariationalAnalysis.proximalOp
        (fun x ↦ (fArrowHurwicz A e₀ 1 x 0 : EReal)) 1 0 ∧
      IsMinOn (fun x ↦ fArrowHurwicz A e₀ 1 x 0 + ‖x - 0‖ ^ 2 / (2 * 1)) Set.univ p₁ ∧
      p₂ = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
        (0 + (1 : ℝ) • gradient (fun y ↦ fArrowHurwicz A e₀ 1 e₀ y) 0) ∧
      p₂ = VariationalAnalysis.proximalOp
        (constrainedReal C (fun y ↦ -fArrowHurwicz A e₀ 1 e₀ y)) 1 0 ∧
      (p₂ ∈ C ∧ IsMaxOn (fun y ↦ fArrowHurwicz A e₀ 1 e₀ y - ‖y - 0‖ ^ 2 / (2 * 1)) C p₂) ∧
      p₂ = VariationalAnalysis.proximalOp
        (constrainedReal C (fun y ↦ ⟪-e₀, A y⟫_ℝ + 1 / 2 * ‖-e₀ - e₀‖ ^ 2)) 1 0 ∧
      p₁ ≠ 0 ∧ p₂ ≠ 0 := by
  intro E e₀ C A p₁ p₂
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hp₁_ne : p₁ ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hp₁_val : p₁ = (0 : E) - ((1 : ℝ) / (1 + 1 * 1)) • (A 0 + (1 : ℝ) • (0 - e₀)) := by
    simp only [map_zero, zero_add, zero_sub, one_smul, smul_neg, sub_neg_eq_add]; norm_num [p₁]
  have hex1 := example_pmsm_hilbert A (0 : E) e₀ one_pos one_pos (0 : E) p₁
  have hp₁_prox := hex1.2.2.2.2.1.mpr hp₁_val
  have hp₁_min := hex1.2.2.2.2.2.mpr (by
    rw [GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]; exact hp₁_val)
  have hp₂_mem : p₂ ∈ C := by simp [C, p₂, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hp₂_proj : p₂ = GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv
      (0 + (1 : ℝ) • gradient (fun y ↦ fArrowHurwicz A e₀ 1 e₀ y) 0) := by
    rw [gradient_fArrowHurwicz_snd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      one_smul, zero_add, GameTheory.hilbertProjection_eq_self _ _ _ hp₂_mem]
  have hp₂_prox := (eq_proximalOp_neg_fArrowHurwicz_snd_iff_eq_hilbertProjection A e₀ 1 one_pos
    hC_ne hC_closed hC_conv e₀ 0 p₂).mpr hp₂_proj
  have hp₂_max := (isMaxOn_fArrowHurwicz_snd_iff_eq_hilbertProjection A e₀ 1 one_pos
    hC_ne hC_closed hC_conv e₀ 0 p₂).mpr hp₂_proj
  have hex2 := example_pmsm_convex A (-e₀) e₀ 1 hC_ne hC_closed hC_conv one_pos (0 : E) p₂
  have hp₂_ex2 : p₂ = VariationalAnalysis.proximalOp
      (constrainedReal C (fun y ↦ ⟪-e₀, A y⟫_ℝ + 1 / 2 * ‖-e₀ - e₀‖ ^ 2)) 1 0 :=
    hex2.2.2.2.2.1.mpr (by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, one_smul,
        sub_neg_eq_add, zero_add, GameTheory.hilbertProjection_eq_self _ _ _ hp₂_mem])
  exact ⟨hC_ne, hC_closed, hC_conv, hp₁_prox, hp₁_min, hp₂_proj, hp₂_prox, hp₂_max, hp₂_ex2,
    hp₁_ne, he₀_ne⟩

end InlineExamplesAndWitness

end Papers.arxiv_2305_17340
