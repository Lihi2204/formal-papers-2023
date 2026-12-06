module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2306_07614.Basic
public import Papers.arxiv_2306_07614.TwoStepKL

import PaperLib.Optimization.FirstOrder.BregmanProximal
import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Two-Step Inertial Bregman PALM Algorithm, Reductions, and Moduli Assumptions

This module formalizes Section 1 Eq. (1.1), Algorithm 3.1, Remark 3.1(i)–(iii), and Assumption 3.1
of Chenzheng Guo and Jing Zhao, *"Two-step inertial Bregman proximal alternating linearized
minimization algorithm for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`, under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1 (1.1): Two-block Euclidean carrier, objective, and partial gradients -/

/-- Euclidean two-block product space `X × Y` with `ℓ²` product norm and inner product. -/
@[nolint defsWithUnderscore]
abbrev TwoBlockSpace (X Y : Type*) := WithLp 2 (X × Y)

/-- Constructor packing `(x, y)` into `TwoBlockSpace X Y`. -/
@[nolint defsWithUnderscore]
def twoBlockMk {X Y : Type*} (x : X) (y : Y) : TwoBlockSpace X Y := WithLp.toLp 2 (x, y)
theorem twoBlockMk_def {X Y : Type*} (x : X) (y : Y) :
    twoBlockMk x y = WithLp.toLp 2 (x, y) := by rfl

/-- First block coordinate projection on `TwoBlockSpace X Y`. -/
@[nolint defsWithUnderscore]
def twoBlockFst {X Y : Type*} (z : TwoBlockSpace X Y) : X := (WithLp.ofLp z).1
/-- Second block coordinate projection on `TwoBlockSpace X Y`. -/
@[nolint defsWithUnderscore]
def twoBlockSnd {X Y : Type*} (z : TwoBlockSpace X Y) : Y := (WithLp.ofLp z).2
theorem twoBlockFst_def {X Y : Type*} (z : TwoBlockSpace X Y) :
    twoBlockFst z = (WithLp.ofLp z).1 := by rfl
theorem twoBlockSnd_def {X Y : Type*} (z : TwoBlockSpace X Y) :
    twoBlockSnd z = (WithLp.ofLp z).2 := by rfl
@[simp, grind =] theorem twoBlockFst_mk {X Y : Type*} (x : X) (y : Y) :
    twoBlockFst (twoBlockMk x y) = x := by rfl
@[simp, grind =] theorem twoBlockSnd_mk {X Y : Type*} (x : X) (y : Y) :
    twoBlockSnd (twoBlockMk x y) = y := by rfl
@[simp, grind =] theorem twoBlockMk_eta {X Y : Type*} (z : TwoBlockSpace X Y) :
    twoBlockMk (twoBlockFst z) (twoBlockSnd z) = z := by rfl
/-- Coordinatewise extensionality for `TwoBlockSpace X Y`. -/
@[scoped ext] theorem twoBlockSpace_ext {X Y : Type*} {z₁ z₂ : TwoBlockSpace X Y}
    (h1 : twoBlockFst z₁ = twoBlockFst z₂) (h2 : twoBlockSnd z₁ = twoBlockSnd z₂) :
    z₁ = z₂ := by rw [← twoBlockMk_eta z₁, ← twoBlockMk_eta z₂, h1, h2]

section TwoBlockGeom
variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
@[simp, grind =] theorem twoBlockFst_zero : twoBlockFst (0 : TwoBlockSpace X Y) = 0 := by rfl
@[simp, grind =] theorem twoBlockSnd_zero : twoBlockSnd (0 : TwoBlockSpace X Y) = 0 := by rfl
@[simp, grind =] theorem twoBlockMk_zero : twoBlockMk (0 : X) (0 : Y) = 0 := by rfl
@[simp, grind =] theorem twoBlockFst_add (z₁ z₂ : TwoBlockSpace X Y) :
    twoBlockFst (z₁ + z₂) = twoBlockFst z₁ + twoBlockFst z₂ := by rfl
@[simp, grind =] theorem twoBlockSnd_add (z₁ z₂ : TwoBlockSpace X Y) :
    twoBlockSnd (z₁ + z₂) = twoBlockSnd z₁ + twoBlockSnd z₂ := by rfl
@[simp, grind =] theorem twoBlockMk_add (x₁ x₂ : X) (y₁ y₂ : Y) :
    twoBlockMk x₁ y₁ + twoBlockMk x₂ y₂ = twoBlockMk (x₁ + x₂) (y₁ + y₂) := by rfl
@[simp, grind =] theorem twoBlockFst_sub (z₁ z₂ : TwoBlockSpace X Y) :
    twoBlockFst (z₁ - z₂) = twoBlockFst z₁ - twoBlockFst z₂ := by rfl
@[simp, grind =] theorem twoBlockSnd_sub (z₁ z₂ : TwoBlockSpace X Y) :
    twoBlockSnd (z₁ - z₂) = twoBlockSnd z₁ - twoBlockSnd z₂ := by rfl
@[simp, grind =] theorem twoBlockMk_sub (x₁ x₂ : X) (y₁ y₂ : Y) :
    twoBlockMk x₁ y₁ - twoBlockMk x₂ y₂ = twoBlockMk (x₁ - x₂) (y₁ - y₂) := by rfl
theorem continuous_twoBlockFst : Continuous (twoBlockFst (X := X) (Y := Y)) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X Y)
theorem continuous_twoBlockSnd : Continuous (twoBlockSnd (X := X) (Y := Y)) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X Y)
theorem continuous_twoBlockMk : Continuous (fun p : X × Y ↦ twoBlockMk p.1 p.2) :=
  WithLp.prod_continuous_toLp 2 X Y
/-- Squared Euclidean norm formula on `TwoBlockSpace X Y`. -/
theorem norm_twoBlockMk_sq (x : X) (y : Y) : ‖twoBlockMk x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [twoBlockMk_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
/-- Squared Euclidean norm in terms of block projections on `TwoBlockSpace X Y`. -/
theorem norm_twoBlockSpace_sq (z : TwoBlockSpace X Y) :
    ‖z‖ ^ 2 = ‖twoBlockFst z‖ ^ 2 + ‖twoBlockSnd z‖ ^ 2 := by
  simpa using norm_twoBlockMk_sq (twoBlockFst z) (twoBlockSnd z)
/-- Coordinate norm domination `‖x‖ ≤ ‖twoBlockMk x y‖` and `‖y‖ ≤ ‖twoBlockMk x y‖`. -/
theorem norm_le_norm_twoBlockMk (x : X) (y : Y) :
    ‖x‖ ≤ ‖twoBlockMk x y‖ ∧ ‖y‖ ≤ ‖twoBlockMk x y‖ := by
  have hsq := norm_twoBlockMk_sq x y
  constructor <;> nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (twoBlockMk x y)]
/-- Triangle norm bound `‖twoBlockMk x y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem norm_twoBlockMk_le_add (x : X) (y : Y) : ‖twoBlockMk x y‖ ≤ ‖x‖ + ‖y‖ := by
  nlinarith [norm_twoBlockMk_sq x y, norm_nonneg x, norm_nonneg y, norm_nonneg (twoBlockMk x y)]
end TwoBlockGeom

/-- Inner product formula on `TwoBlockSpace X Y`. -/
theorem inner_twoBlockMk {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (x₁ x₂ : X) (y₁ y₂ : Y) :
    ⟪twoBlockMk x₁ y₁, twoBlockMk x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [twoBlockMk_def, twoBlockMk_def, WithLp.prod_inner_apply]
/-- Coupled two-block objective `L(x, y) = f(x) + Q(x, y) + g(y)` from problem (1.1). -/
@[nolint defsWithUnderscore]
def twoBlockObj {X Y : Type*} (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (g : Y → EReal)
    (z : TwoBlockSpace X Y) : EReal := f (twoBlockFst z) + (Q z : EReal) + g (twoBlockSnd z)
theorem twoBlockObj_def {X Y : Type*} (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (g : Y → EReal)
    (z : TwoBlockSpace X Y) :
    twoBlockObj f Q g z = f (twoBlockFst z) + (Q z : EReal) + g (twoBlockSnd z) := by rfl
@[simp, grind =] theorem twoBlockObj_apply {X Y : Type*} (f : X → EReal)
    (Q : TwoBlockSpace X Y → ℝ) (g : Y → EReal) (z : TwoBlockSpace X Y) :
    twoBlockObj f Q g z = f (twoBlockFst z) + (Q z : EReal) + g (twoBlockSnd z) := by rfl
theorem twoBlockObj_mk {X Y : Type*} (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (g : Y → EReal)
    (x : X) (y : Y) :
    twoBlockObj f Q g (twoBlockMk x y) = f x + (Q (twoBlockMk x y) : EReal) + g y := by rfl
/-- Partial gradient `∇_x Q(x, y)` of a smooth coupling `Q : TwoBlockSpace X Y → ℝ`. -/
@[nolint defsWithUnderscore]
def blockGradX {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Q : TwoBlockSpace X Y → ℝ) (x : X) (y : Y) : X := gradient (fun x' ↦ Q (twoBlockMk x' y)) x
theorem blockGradX_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (Q : TwoBlockSpace X Y → ℝ) (x : X) (y : Y) :
    blockGradX Q x y = gradient (fun x' ↦ Q (twoBlockMk x' y)) x := by rfl
@[simp, grind =] theorem blockGradX_apply {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (Q : TwoBlockSpace X Y → ℝ) (x : X) (y : Y) :
    blockGradX Q x y = gradient (fun x' ↦ Q (twoBlockMk x' y)) x := by rfl
/-- Partial gradient `∇_y Q(x, y)` of a smooth coupling `Q : TwoBlockSpace X Y → ℝ`. -/
@[nolint defsWithUnderscore]
def blockGradY {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Q : TwoBlockSpace X Y → ℝ) (x : X) (y : Y) : Y := gradient (fun y' ↦ Q (twoBlockMk x y')) y
theorem blockGradY_def {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (Q : TwoBlockSpace X Y → ℝ) (x : X) (y : Y) :
    blockGradY Q x y = gradient (fun y' ↦ Q (twoBlockMk x y')) y := by rfl
@[simp, grind =] theorem blockGradY_apply {X Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (Q : TwoBlockSpace X Y → ℝ) (x : X) (y : Y) :
    blockGradY Q x y = gradient (fun y' ↦ Q (twoBlockMk x y')) y := by rfl
/-- Smoothness of the `x`-slice `x' ↦ Q(x', y)` when `ContDiff ℝ 1 Q`. -/
theorem contDiff_blockX {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {Q : TwoBlockSpace X Y → ℝ}
    (hQ : ContDiff ℝ 1 Q) (y : Y) : ContDiff ℝ 1 (fun x' ↦ Q (twoBlockMk x' y)) :=
  hQ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm :
    X × Y →L[ℝ] TwoBlockSpace X Y).contDiff.comp (contDiff_id.prodMk contDiff_const))
/-- Smoothness of the `y`-slice `y' ↦ Q(x, y')` when `ContDiff ℝ 1 Q`. -/
theorem contDiff_blockY {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {Q : TwoBlockSpace X Y → ℝ}
    (hQ : ContDiff ℝ 1 Q) (x : X) : ContDiff ℝ 1 (fun y' ↦ Q (twoBlockMk x y')) :=
  hQ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm :
    X × Y →L[ℝ] TwoBlockSpace X Y).contDiff.comp (contDiff_const.prodMk contDiff_id))

section BlockGradients
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
/-- Partial gradient identity in the first block at a differentiable point `(x, y)`. -/
theorem hasGradientAt_blockX {Q : TwoBlockSpace X Y → ℝ} {x : X} {y : Y}
    (hQ : DifferentiableAt ℝ Q (twoBlockMk x y)) :
    HasGradientAt (fun x' ↦ Q (twoBlockMk x' y))
      (twoBlockFst (gradient Q (twoBlockMk x y))) x := by
  let sym : X × Y →L[ℝ] TwoBlockSpace X Y := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm
  have hmk : HasFDerivAt (fun x' : X ↦ twoBlockMk x' y) (sym.comp (.inl ℝ X Y)) x :=
    sym.hasFDerivAt.comp x
      (by simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hQ.hasGradientAt.hasFDerivAt.comp x hmk).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    InnerProductSpace.toDual_apply_apply]
  change ⟪gradient Q (twoBlockMk x y), twoBlockMk v 0⟫_ℝ = _
  rw [← twoBlockMk_eta (gradient Q (twoBlockMk x y)), inner_twoBlockMk]; simp
/-- Partial gradient identity in the second block at a differentiable point `(x, y)`. -/
theorem hasGradientAt_blockY {Q : TwoBlockSpace X Y → ℝ} {x : X} {y : Y}
    (hQ : DifferentiableAt ℝ Q (twoBlockMk x y)) :
    HasGradientAt (fun y' ↦ Q (twoBlockMk x y'))
      (twoBlockSnd (gradient Q (twoBlockMk x y))) y := by
  let sym : X × Y →L[ℝ] TwoBlockSpace X Y := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm
  have hmk : HasFDerivAt (fun y' : Y ↦ twoBlockMk x y') (sym.comp (.inr ℝ X Y)) y :=
    sym.hasFDerivAt.comp y
      (by simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hQ.hasGradientAt.hasFDerivAt.comp y hmk).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    InnerProductSpace.toDual_apply_apply]
  change ⟪gradient Q (twoBlockMk x y), twoBlockMk 0 w⟫_ℝ = _
  rw [← twoBlockMk_eta (gradient Q (twoBlockMk x y)), inner_twoBlockMk]; simp
/-- Joint gradient splitting `∇Q(x, y) = (∇_x Q(x, y), ∇_y Q(x, y))`. -/
theorem gradient_eq_twoBlockMk_blockGrad {Q : TwoBlockSpace X Y → ℝ} {x : X} {y : Y}
    (hQ : DifferentiableAt ℝ Q (twoBlockMk x y)) :
    gradient Q (twoBlockMk x y) = twoBlockMk (blockGradX Q x y) (blockGradY Q x y) := by
  rw [← twoBlockMk_eta (gradient Q (twoBlockMk x y)), blockGradX_apply, blockGradY_apply,
    (hasGradientAt_blockX hQ).gradient, (hasGradientAt_blockY hQ).gradient]
/-- Separable-plus-smooth subdifferential inclusion `(u + ∇_x Q, v + ∇_y Q) ∈ ∂L(x, y)`. -/
theorem mem_innerLimitingSubdiff_twoBlockObj {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ}
    {g : Y → EReal} {x u : X} {y v : Y} (hQ : ContDiffAt ℝ 1 Q (twoBlockMk x y))
    (hu : u ∈ VariationalAnalysis.innerLimitingSubdiff f x)
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff g y) :
    twoBlockMk (u + blockGradX Q x y) (v + blockGradY Q x y) ∈
      VariationalAnalysis.innerLimitingSubdiff (twoBlockObj f Q g) (twoBlockMk x y) := by
  have hfun : twoBlockObj f Q g =
      fun z ↦ (f (twoBlockFst z) + g (twoBlockSnd z)) + (Q z : EReal) := by
    ext z; rw [twoBlockObj_def]; ac_rfl
  rw [hfun, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hQ,
    gradient_eq_twoBlockMk_blockGrad (hQ.differentiableAt one_ne_zero), twoBlockMk_sub,
    add_sub_cancel_right, add_sub_cancel_right, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  let e : TwoBlockSpace X Y ≃L[ℝ] X × Y := WithLp.prodContinuousLinearEquiv 2 ℝ X Y
  have hprod := VariationalAnalysis.mem_limitingSubdiff_add_prod
    (VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hu)
    (VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hv)
  have hpull := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e
    (φ := fun p : X × Y ↦ f p.1 + g p.2) (x := twoBlockMk x y)
    (ξ := (innerSL ℝ u).comp (.fst ℝ X Y) + (innerSL ℝ v).comp (.snd ℝ X Y))).2 hprod
  have hξ : ((innerSL ℝ u).comp (.fst ℝ X Y) + (innerSL ℝ v).comp (.snd ℝ X Y)).comp
      (e : TwoBlockSpace X Y →L[ℝ] X × Y) = innerSL ℝ (twoBlockMk u v) := by
    ext z; simp only [ContinuousLinearMap.comp_apply, add_apply, innerSL_apply_apply]
    rw [← twoBlockMk_eta z, inner_twoBlockMk]; rfl
  rwa [hξ] at hpull
end BlockGradients

/-! ### Section 3: Algorithm 3.1 (TiBPALM), Eq. (3.1), and iterate existence -/

/-- First-block subproblem objective in Algorithm 3.1 Eq. (3.1). -/
@[nolint defsWithUnderscore]
def tiBPALMXSubObj {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (φ₁ : X → ℝ)
    (α₁k α₂k : ℝ) (xk xPrev xPrev2 : X) (yk : Y) (x : X) : EReal :=
  f x + ((⟪x, blockGradX Q xk yk⟫_ℝ + bregmanDivergence φ₁ x xk +
    α₁k * ⟪x, xPrev - xk⟫_ℝ + α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ : ℝ) : EReal)
theorem tiBPALMXSubObj_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (φ₁ : X → ℝ)
    (α₁k α₂k : ℝ) (xk xPrev xPrev2 : X) (yk : Y) (x : X) :
    tiBPALMXSubObj f Q φ₁ α₁k α₂k xk xPrev xPrev2 yk x = f x + ((⟪x, blockGradX Q xk yk⟫_ℝ +
      bregmanDivergence φ₁ x xk + α₁k * ⟪x, xPrev - xk⟫_ℝ +
      α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ : ℝ) : EReal) := by rfl
@[simp, grind =] theorem tiBPALMXSubObj_apply {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ)
    (φ₁ : X → ℝ) (α₁k α₂k : ℝ) (xk xPrev xPrev2 : X) (yk : Y) (x : X) :
    tiBPALMXSubObj f Q φ₁ α₁k α₂k xk xPrev xPrev2 yk x = f x + ((⟪x, blockGradX Q xk yk⟫_ℝ +
      bregmanDivergence φ₁ x xk + α₁k * ⟪x, xPrev - xk⟫_ℝ +
      α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ : ℝ) : EReal) := by rfl

/-- Second-block subproblem objective in Algorithm 3.1 Eq. (3.1). -/
@[nolint defsWithUnderscore]
def tiBPALMYSubObj {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : Y → EReal) (Q : TwoBlockSpace X Y → ℝ) (φ₂ : Y → ℝ)
    (β₁k β₂k : ℝ) (xNext : X) (yk yPrev yPrev2 : Y) (y : Y) : EReal :=
  g y + ((⟪y, blockGradY Q xNext yk⟫_ℝ + bregmanDivergence φ₂ y yk +
    β₁k * ⟪y, yPrev - yk⟫_ℝ + β₂k * ⟪y, yPrev2 - yPrev⟫_ℝ : ℝ) : EReal)
theorem tiBPALMYSubObj_def {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (g : Y → EReal) (Q : TwoBlockSpace X Y → ℝ) (φ₂ : Y → ℝ)
    (β₁k β₂k : ℝ) (xNext : X) (yk yPrev yPrev2 : Y) (y : Y) :
    tiBPALMYSubObj g Q φ₂ β₁k β₂k xNext yk yPrev yPrev2 y = g y + ((⟪y, blockGradY Q xNext yk⟫_ℝ +
      bregmanDivergence φ₂ y yk + β₁k * ⟪y, yPrev - yk⟫_ℝ +
      β₂k * ⟪y, yPrev2 - yPrev⟫_ℝ : ℝ) : EReal) := by rfl
@[simp, grind =] theorem tiBPALMYSubObj_apply {X Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (g : Y → EReal) (Q : TwoBlockSpace X Y → ℝ)
    (φ₂ : Y → ℝ) (β₁k β₂k : ℝ) (xNext : X) (yk yPrev yPrev2 : Y) (y : Y) :
    tiBPALMYSubObj g Q φ₂ β₁k β₂k xNext yk yPrev yPrev2 y = g y + ((⟪y, blockGradY Q xNext yk⟫_ℝ +
      bregmanDivergence φ₂ y yk + β₁k * ⟪y, yPrev - yk⟫_ℝ +
      β₂k * ⟪y, yPrev2 - yPrev⟫_ℝ : ℝ) : EReal) := by rfl

section AlgoAndSpecialCases
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sequence predicate for Algorithm 3.1 (TiBPALM), Eq. (3.1), with initial history
`(x_{-2}, y_{-2}) = (x_{-1}, y_{-1}) = (x_0, y_0)` and inertial weights in `[0, α₁]`, `[0, α₂]`. -/
@[nolint defsWithUnderscore]
def IsTiBPALMSeq (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (g : Y → EReal)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (α₁ α₂ : ℝ) (α₁k β₁k α₂k β₂k : ℕ → ℝ)
    (x : ℕ → X) (y : ℕ → Y) : Prop :=
  twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
    (∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂) ∧
    (∀ k : ℕ, IsMinOn (tiBPALMXSubObj f Q φ₁ (α₁k k) (α₂k k) (x k)
      (seqExt (x 0) (x 0) x (k + 1)) (seqExt (x 0) (x 0) x k) (y k)) Set.univ (x (k + 1))) ∧
    (∀ k : ℕ, IsMinOn (tiBPALMYSubObj g Q φ₂ (β₁k k) (β₂k k) (x (k + 1)) (y k)
      (seqExt (y 0) (y 0) y (k + 1)) (seqExt (y 0) (y 0) y k)) Set.univ (y (k + 1)))

theorem isTiBPALMSeq_def (f : X → EReal) (Q : TwoBlockSpace X Y → ℝ) (g : Y → EReal)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (α₁ α₂ : ℝ) (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) :
    IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y =
      (twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
        (∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
          α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂) ∧
        (∀ k : ℕ, IsMinOn (tiBPALMXSubObj f Q φ₁ (α₁k k) (α₂k k) (x k)
          (seqExt (x 0) (x 0) x (k + 1)) (seqExt (x 0) (x 0) x k) (y k)) Set.univ (x (k + 1))) ∧
        (∀ k : ℕ, IsMinOn (tiBPALMYSubObj g Q φ₂ (β₁k k) (β₂k k) (x (k + 1)) (y k)
          (seqExt (y 0) (y 0) y (k + 1)) (seqExt (y 0) (y 0) y k)) Set.univ (y (k + 1)))) := by rfl

@[simp, grind =] theorem isTiBPALMSeq_iff {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ}
    {g : Y → EReal} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    {x : ℕ → X} {y : ℕ → Y} :
    IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y ↔
      twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
        (∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
          α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂) ∧
        (∀ k : ℕ, IsMinOn (tiBPALMXSubObj f Q φ₁ (α₁k k) (α₂k k) (x k)
          (seqExt (x 0) (x 0) x (k + 1)) (seqExt (x 0) (x 0) x k) (y k)) Set.univ (x (k + 1))) ∧
        (∀ k : ℕ, IsMinOn (tiBPALMYSubObj g Q φ₂ (β₁k k) (β₂k k) (x (k + 1)) (y k)
          (seqExt (y 0) (y 0) y (k + 1)) (seqExt (y 0) (y 0) y k)) Set.univ (y (k + 1))) := by rfl
end AlgoAndSpecialCases

private lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E]
    {σ : E → EReal} {q : E → ℝ} (hσ : LowerSemicontinuous σ) (hq : Continuous q) :
    LowerSemicontinuous (fun z ↦ σ z + (q z : EReal)) := by
  intro z y hy; change y < σ z + (q z : EReal) at hy
  cases y with
  | bot =>
    have hσz : (⊥ : EReal) < σ z := bot_lt_iff_ne_bot.2 fun hb ↦ by
      rw [hb, EReal.bot_add] at hy; exact not_lt_bot hy
    filter_upwards [hσ z ⊥ hσz] with w hw
    exact bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨bot_lt_iff_ne_bot.1 hw, EReal.coe_ne_bot _⟩)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hσz : ((r - q z : ℝ) : EReal) < σ z := by
      rcases eq_or_ne (σ z) ⊥ with hb | hb
      · rw [hb, EReal.bot_add] at hy; exact False.elim (not_lt_bot hy)
      · rcases eq_or_ne (σ z) ⊤ with ht | ht
        · rw [ht]; exact EReal.coe_lt_top _
        · rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
          rw [← EReal.coe_toReal ht hb, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between hσz
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, t = (s : EReal) := by
      cases t with
      | bot => exact False.elim (not_lt_bot ht1)
      | top => exact False.elim (not_top_lt ht2)
      | coe s => exact ⟨s, rfl⟩
    have hrs : r - q z < s := EReal.coe_lt_coe_iff.1 ht1
    filter_upwards [hσ z (s : EReal) ht2,
      (hq.continuousAt (x := z)).eventually (Ioi_mem_nhds (by linarith : r - s < q z))] with w hw hq
    calc (r : EReal) = (s : EReal) + ((r - s : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ < σ w + (q w : EReal) := EReal.add_lt_add_of_lt_of_le hw (EReal.coe_le_coe_iff.2 hq.le)
          (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

private lemma exists_isMinOn_compact_lsc {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) {Φ : E → EReal}
    (hΦ : LowerSemicontinuous Φ) : ∃ y ∈ K, IsMinOn Φ K y := by
  let S : K → Set E := fun z ↦ K ∩ {w | Φ w ≤ Φ z.1}
  have hS_dir : Directed (· ⊇ ·) S := fun z₁ z₂ ↦ by
    rcases le_total (Φ z₁.1) (Φ z₂.1) with hle | hle
    · exact ⟨z₁, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.trans hle⟩⟩
    · exact ⟨z₂, fun _ h ↦ ⟨h.1, h.2.trans hle⟩, fun _ h ↦ h⟩
  have : Nonempty K := hKne.to_subtype
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hS_dir
    (fun z ↦ ⟨z.1, z.2, show Φ z.1 ≤ Φ z.1 from le_rfl⟩)
    (fun z ↦ hK.inter_right (hΦ.isClosed_preimage (Φ z.1)))
    (fun z ↦ hK.isClosed.inter (hΦ.isClosed_preimage (Φ z.1)))
  obtain ⟨z₀, hz₀⟩ := hKne
  exact ⟨y, (mem_iInter.1 hy ⟨z₀, hz₀⟩).1, fun z hz ↦ (mem_iInter.1 hy ⟨z, hz⟩).2⟩

private lemma exists_isMinOn_linear_bregman {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {σ : E → EReal} {φ : E → ℝ} {θ : ℝ}
    (hprop : VariationalAnalysis.IsProperPotential σ) (hlsc : LowerSemicontinuous σ)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ σ x) (hθ : 0 < θ)
    (hφ_sc : StrongConvexOn Set.univ θ φ) (hφ_c1 : ContDiff ℝ 1 φ) (c v : E) :
    ∃ xNext : E, IsMinOn (fun x ↦ σ x + ((⟪x, v⟫_ℝ + bregmanDivergence φ x c : ℝ) : EReal))
      Set.univ xNext := by
  obtain ⟨z₀, hz₀_top⟩ := hprop.exists_ne_top; rcases hbdd with ⟨m, hm⟩
  let q : E → ℝ := fun x ↦ ⟪x, v⟫_ℝ + bregmanDivergence φ x c
  let Φ : E → EReal := fun x ↦ σ x + (q x : EReal)
  have hφ_diff : DifferentiableAt ℝ φ c := hφ_c1.differentiable one_ne_zero c
  have hq_cont : Continuous q := by
    rw [show q = fun x ↦ ⟪x, v⟫_ℝ + (φ x - φ c - ⟪gradient φ c, x - c⟫_ℝ) from
      funext fun x ↦ by simp only [q, bregmanDivergence_eq_sub_inner_gradient hφ_diff x]]
    exact (continuous_id.inner continuous_const).add ((hφ_c1.continuous.sub continuous_const).sub
      (continuous_const.inner (continuous_id.sub continuous_const)))
  let c₀ : ℝ := (σ z₀).toReal + q z₀
  have hΦz₀ : Φ z₀ = (c₀ : EReal) := by
    simp only [Φ, c₀, EReal.coe_add, EReal.coe_toReal hz₀_top (hprop.ne_bot z₀)]
  let A : ℝ := ‖v‖; let B : ℝ := ⟪c, v⟫_ℝ
  let R : ℝ := max (dist c z₀) ((2 * A / θ) + Real.sqrt (max 0 (2 / θ * (c₀ - m - B))) + 1)
  have hz₀_mem : z₀ ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_comm]; exact le_max_left _ _
  obtain ⟨xNext, _, hminK⟩ := exists_isMinOn_compact_lsc (isCompact_closedBall c R)
    ⟨z₀, hz₀_mem⟩ (lowerSemicontinuous_add_coe hlsc hq_cont)
  refine ⟨xNext, isMinOn_univ_iff.2 fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall c R
  · exact hminK hx
  · have hdist_gt : R < ‖x - c‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hR : (2 * A / θ) + Real.sqrt (max 0 (2 / θ * (c₀ - m - B))) + 1 ≤ R := le_max_right _ _
    have hnorm_gt : (2 * A / θ) + Real.sqrt (max 0 (2 / θ * (c₀ - m - B))) < ‖x - c‖ := by linarith
    have hA_nn : 0 ≤ A := norm_nonneg _
    have hquad_pos : c₀ - m - B < (θ / 2) * ‖x - c‖ ^ 2 - A * ‖x - c‖ := by
      have hsq : max 0 (2 / θ * (c₀ - m - B)) < (‖x - c‖ - 2 * A / θ) ^ 2 := by
        nlinarith [Real.sq_sqrt (le_max_left (0 : ℝ) (2 / θ * (c₀ - m - B))),
          Real.sqrt_nonneg (max 0 (2 / θ * (c₀ - m - B)))]
      have h2 : 2 / θ * (c₀ - m - B) < ‖x - c‖ * (‖x - c‖ - 2 * A / θ) := by
        have h0 : 0 ≤ 2 * A / θ := by positivity
        nlinarith [le_max_right (0 : ℝ) (2 / θ * (c₀ - m - B)),
          Real.sqrt_nonneg (max 0 (2 / θ * (c₀ - m - B)))]
      have h3 := mul_lt_mul_of_pos_left h2 (half_pos hθ)
      have h4 : (θ / 2) * (2 / θ * (c₀ - m - B)) = c₀ - m - B := by field_simp [hθ.ne']
      have h5 : (θ / 2) * (‖x - c‖ * (‖x - c‖ - 2 * A / θ)) =
          (θ / 2) * ‖x - c‖ ^ 2 - A * ‖x - c‖ := by field_simp [hθ.ne']
      linarith
    have hbreg_ge := bregmanDivergence_ge_of_strongConvexOn hφ_sc (mem_univ x) (mem_univ c) hφ_diff
    have hinner_ge : B - A * ‖x - c‖ ≤ ⟪x, v⟫_ℝ := by
      have hsplit : ⟪x, v⟫_ℝ = ⟪c, v⟫_ℝ + ⟪x - c, v⟫_ℝ := by rw [inner_sub_left]; ring
      linarith [(abs_le.1 (abs_real_inner_le_norm (x - c) v)).1]
    refine (hminK hz₀_mem).trans (show Φ z₀ ≤ Φ x from ?_); rw [hΦz₀]
    exact (EReal.coe_le_coe_iff.2 (by dsimp [q]; linarith)).trans
      ((EReal.coe_add m (q x)).trans_le (add_le_add (hm x) le_rfl))

/-- Well-definedness of Algorithm 3.1: under properness, lower semicontinuity, lower boundedness of
`f` and `g`, and `C¹` strong convexity of `φ₁, φ₂` on proper real Hilbert spaces, every initial
point `(x₀, y₀) ∈ effectiveDom L` admits an infinite sequence generated by Algorithm 3.1. -/
theorem exists_tiBPALMSeq {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [ProperSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [ProperSpace Y]
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {θ₁ θ₂ α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hf_prop : VariationalAnalysis.IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ mf : ℝ, ∀ x, (mf : EReal) ≤ f x)
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hg_bdd : ∃ mg : ℝ, ∀ y, (mg : EReal) ≤ g y)
    (hθ₁ : 0 < θ₁) (hφ₁_sc : StrongConvexOn Set.univ θ₁ φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (hθ₂ : 0 < θ₂) (hφ₂_sc : StrongConvexOn Set.univ θ₂ φ₂) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hweights : ∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂)
    {x₀ : X} {y₀ : Y} (hdom : twoBlockMk x₀ y₀ ∈ effectiveDom (twoBlockObj f Q g)) :
    ∃ (x : ℕ → X) (y : ℕ → Y), x 0 = x₀ ∧ y 0 = y₀ ∧
      IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y := by
  have hxStep : ∀ (k : ℕ) (xk xPrev xPrev2 : X) (yk : Y),
      ∃ xNext : X, IsMinOn (tiBPALMXSubObj f Q φ₁ (α₁k k) (α₂k k) xk xPrev xPrev2 yk)
        Set.univ xNext := fun k xk xPrev xPrev2 yk ↦ by
    obtain ⟨xNext, h⟩ := exists_isMinOn_linear_bregman hf_prop hf_lsc hf_bdd hθ₁ hφ₁_sc hφ₁_c1 xk
      (blockGradX Q xk yk + α₁k k • (xPrev - xk) + α₂k k • (xPrev2 - xPrev))
    refine ⟨xNext, ?_⟩; convert h using 1; ext x
    simp only [tiBPALMXSubObj_apply, inner_add_right, inner_smul_right]; ring_nf
  have hyStep : ∀ (k : ℕ) (xNext : X) (yk yPrev yPrev2 : Y),
      ∃ yNext : Y, IsMinOn (tiBPALMYSubObj g Q φ₂ (β₁k k) (β₂k k) xNext yk yPrev yPrev2)
        Set.univ yNext := fun k xNext yk yPrev yPrev2 ↦ by
    obtain ⟨yNext, h⟩ := exists_isMinOn_linear_bregman hg_prop hg_lsc hg_bdd hθ₂ hφ₂_sc hφ₂_c1 yk
      (blockGradY Q xNext yk + β₁k k • (yPrev - yk) + β₂k k • (yPrev2 - yPrev))
    refine ⟨yNext, ?_⟩; convert h using 1; ext y
    simp only [tiBPALMYSubObj_apply, inner_add_right, inner_smul_right]; ring_nf
  let step : ℕ → (X × X × X) × (Y × Y × Y) → (X × X × X) × (Y × Y × Y) := fun k st ↦
    let xNext := Classical.choose (hxStep k st.1.1 st.1.2.1 st.1.2.2 st.2.1)
    let yNext := Classical.choose (hyStep k xNext st.2.1 st.2.2.1 st.2.2.2)
    ((xNext, st.1.1, st.1.2.1), (yNext, st.2.1, st.2.2.1))
  let state : ℕ → (X × X × X) × (Y × Y × Y) := Nat.rec ((x₀, x₀, x₀), (y₀, y₀, y₀)) step
  let x : ℕ → X := fun k ↦ (state k).1.1; let y : ℕ → Y := fun k ↦ (state k).2.1
  have hx0 : x 0 = x₀ := rfl; have hy0 : y 0 = y₀ := rfl
  have hhist : ∀ k : ℕ,
      (state k).1.2.1 = seqExt x₀ x₀ x (k + 1) ∧ (state k).1.2.2 = seqExt x₀ x₀ x k ∧
      (state k).2.2.1 = seqExt y₀ y₀ y (k + 1) ∧ (state k).2.2.2 = seqExt y₀ y₀ y k := fun k ↦ by
    induction k with
    | zero => simp [state, seqExt_zero, seqExt_one]
    | succ k ih =>
      exact ⟨(seqExt_add_two x₀ x₀ x k).symm, ih.1, (seqExt_add_two y₀ y₀ y k).symm, ih.2.2.1⟩
  refine ⟨x, y, hx0, hy0, isTiBPALMSeq_iff.2 ⟨hdom, hα₁, hα₂, hweights, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · rcases hhist k with ⟨hx1, hx2, _, _⟩; rw [hx0, ← hx1, ← hx2]
    exact Classical.choose_spec
      (hxStep k (state k).1.1 (state k).1.2.1 (state k).1.2.2 (state k).2.1)
  · rcases hhist k with ⟨_, _, hy1, hy2⟩; rw [hy0, ← hy1, ← hy2]
    exact Classical.choose_spec (hyStep k (x (k + 1)) (state k).2.1 (state k).2.2.1 (state k).2.2.2)

/-! ### Remark 3.1(i)–(iii): Euclidean quadratic (3.2), one-step, PALM (1.4), iBPALM, and BPALM -/

section SpecialCases
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma bregmanDivergence_inv_two_mul_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (lam : ℝ) (u v : E) :
    bregmanDivergence (fun z : E ↦ (1 / (2 * lam)) * ‖z‖ ^ 2) u v =
      (1 / (2 * lam)) * ‖u - v‖ ^ 2 := by
  rw [bregmanDivergence_const_mul, bregmanDivergence_norm_sq]

/-- Remark 3.1(i): Eq. (3.2) equivalence for `φ₁(x) = (1/(2λ)) ‖x‖²`, `φ₂(y) = (1/(2μ)) ‖y‖²`. -/
theorem remark31_i_euclidean_iff {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {lam mu α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y} :
    IsTiBPALMSeq f Q g (fun u ↦ (1 / (2 * lam)) * ‖u‖ ^ 2) (fun v ↦ (1 / (2 * mu)) * ‖v‖ ^ 2)
        α₁ α₂ α₁k β₁k α₂k β₂k x y ↔
      twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
        (∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
          α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂) ∧
        (∀ k : ℕ, IsMinOn (fun u ↦ f u + ((⟪u, blockGradX Q (x k) (y k)⟫_ℝ +
          (1 / (2 * lam)) * ‖u - x k‖ ^ 2 + α₁k k * ⟪u, seqExt (x 0) (x 0) x (k + 1) - x k⟫_ℝ +
          α₂k k * ⟪u, seqExt (x 0) (x 0) x k - seqExt (x 0) (x 0) x (k + 1)⟫_ℝ : ℝ) : EReal))
          Set.univ (x (k + 1))) ∧
        (∀ k : ℕ, IsMinOn (fun v ↦ g v + ((⟪v, blockGradY Q (x (k + 1)) (y k)⟫_ℝ +
          (1 / (2 * mu)) * ‖v - y k‖ ^ 2 + β₁k k * ⟪v, seqExt (y 0) (y 0) y (k + 1) - y k⟫_ℝ +
          β₂k k * ⟪v, seqExt (y 0) (y 0) y k - seqExt (y 0) (y 0) y (k + 1)⟫_ℝ : ℝ) : EReal))
          Set.univ (y (k + 1))) := by
  rw [isTiBPALMSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun k ↦ ?_)
  · rw [show tiBPALMXSubObj f Q (fun u ↦ (1 / (2 * lam)) * ‖u‖ ^ 2) (α₁k k) (α₂k k) (x k)
        (seqExt (x 0) (x 0) x (k + 1)) (seqExt (x 0) (x 0) x k) (y k) = _ from
      funext fun u ↦ by rw [tiBPALMXSubObj_apply, bregmanDivergence_inv_two_mul_sq]]
  · rw [show tiBPALMYSubObj g Q (fun v ↦ (1 / (2 * mu)) * ‖v‖ ^ 2) (β₁k k) (β₂k k) (x (k + 1))
        (y k) (seqExt (y 0) (y 0) y (k + 1)) (seqExt (y 0) (y 0) y k) = _ from
      funext fun v ↦ by rw [tiBPALMYSubObj_apply, bregmanDivergence_inv_two_mul_sq]]

/-- Remark 3.1(i) one-step reduction: setting `α₂k = β₂k = 0` in Eq. (3.2). -/
theorem remark31_i_oneStep_iff {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {lam mu α₁ : ℝ} {α₁k β₁k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y} :
    IsTiBPALMSeq f Q g (fun u ↦ (1 / (2 * lam)) * ‖u‖ ^ 2) (fun v ↦ (1 / (2 * mu)) * ‖v‖ ^ 2)
        α₁ 0 α₁k β₁k (fun _ ↦ 0) (fun _ ↦ 0) x y ↔
      twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧ 0 ≤ α₁ ∧
        (∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁) ∧
        (∀ k : ℕ, IsMinOn (fun u ↦ f u + ((⟪u, blockGradX Q (x k) (y k)⟫_ℝ +
          (1 / (2 * lam)) * ‖u - x k‖ ^ 2 +
          α₁k k * ⟪u, seqExt (x 0) (x 0) x (k + 1) - x k⟫_ℝ : ℝ) : EReal))
          Set.univ (x (k + 1))) ∧
        (∀ k : ℕ, IsMinOn (fun v ↦ g v + ((⟪v, blockGradY Q (x (k + 1)) (y k)⟫_ℝ +
          (1 / (2 * mu)) * ‖v - y k‖ ^ 2 +
          β₁k k * ⟪v, seqExt (y 0) (y 0) y (k + 1) - y k⟫_ℝ : ℝ) : EReal))
          Set.univ (y (k + 1))) := by
  rw [remark31_i_euclidean_iff]
  simp only [le_refl, true_and, Set.mem_Icc, and_self, and_true, zero_mul, add_zero]

private lemma isMinOn_add_const_coe_iff {E : Type*} {φ : E → EReal} (c : ℝ) {u : E} :
    IsMinOn (fun z ↦ φ z + (c : EReal)) Set.univ u ↔ IsMinOn φ Set.univ u := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (c : EReal)⟩
  have hcancel : ∀ w : EReal, w + (c : EReal) + ((-c : ℝ) : EReal) = w := fun w ↦ by
    cases w with
    | bot => rw [EReal.bot_add, EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe]
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have h2 := add_le_add_left h ((-c : ℝ) : EReal)
  rwa [hcancel (φ u), hcancel (φ z)] at h2

/-- Remark 3.1(i) PALM reduction: setting all inertial parameters to `0` recovers PALM (1.4)
with constant stepsizes `λ, μ > 0`, expressed via `TauCeti.moreauYosidaResolvent`. -/
theorem remark31_i_palm_iff {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {x : ℕ → X} {y : ℕ → Y} :
    IsTiBPALMSeq f Q g (fun u ↦ (1 / (2 * lam)) * ‖u‖ ^ 2) (fun v ↦ (1 / (2 * mu)) * ‖v‖ ^ 2)
        0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x y ↔
      twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧
        (∀ k : ℕ, x (k + 1) ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal lam)
          (x k - lam • blockGradX Q (x k) (y k))) ∧
        (∀ k : ℕ, y (k + 1) ∈ TauCeti.moreauYosidaResolvent g (Real.toNNReal mu)
          (y k - mu • blockGradY Q (x (k + 1)) (y k))) := by
  rw [remark31_i_oneStep_iff]
  simp only [le_refl, true_and, Set.mem_Icc, and_self, implies_true, zero_mul, add_zero]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun k ↦ ?_)
  · rw [show (fun u : X ↦ f u + ((⟪u, blockGradX Q (x k) (y k)⟫_ℝ +
          (1 / (2 * lam)) * ‖u - x k‖ ^ 2 : ℝ) : EReal)) =
        fun u : X ↦ (f u + ((⟪u - x k, blockGradX Q (x k) (y k)⟫_ℝ +
          ((1 / lam) / 2) * ‖u - x k‖ ^ 2 : ℝ) : EReal)) +
          ((⟪x k, blockGradX Q (x k) (y k)⟫_ℝ : ℝ) : EReal) from
        funext fun u ↦ by rw [add_assoc, ← EReal.coe_add, inner_sub_left]; congr 2; ring,
      isMinOn_add_const_coe_iff,
      mem_moreauYosidaResolvent_sub_smul_iff (one_div_pos.2 hlam), one_div_one_div]
  · rw [show (fun v : Y ↦ g v + ((⟪v, blockGradY Q (x (k + 1)) (y k)⟫_ℝ +
          (1 / (2 * mu)) * ‖v - y k‖ ^ 2 : ℝ) : EReal)) =
        fun v : Y ↦ (g v + ((⟪v - y k, blockGradY Q (x (k + 1)) (y k)⟫_ℝ +
          ((1 / mu) / 2) * ‖v - y k‖ ^ 2 : ℝ) : EReal)) +
          ((⟪y k, blockGradY Q (x (k + 1)) (y k)⟫_ℝ : ℝ) : EReal) from
        funext fun v ↦ by rw [add_assoc, ← EReal.coe_add, inner_sub_left]; congr 2; ring,
      isMinOn_add_const_coe_iff,
      mem_moreauYosidaResolvent_sub_smul_iff (one_div_pos.2 hmu), one_div_one_div]

/-- Remark 3.1(ii): setting `α₂k = β₂k = 0` reduces Algorithm 3.1 to one-step iBPALM. -/
theorem remark31_ii_iBPALM_iff {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {α₁ : ℝ} {α₁k β₁k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y} :
    IsTiBPALMSeq f Q g φ₁ φ₂ α₁ 0 α₁k β₁k (fun _ ↦ 0) (fun _ ↦ 0) x y ↔
      twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧ 0 ≤ α₁ ∧
        (∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁) ∧
        (∀ k : ℕ, IsMinOn (fun u ↦ f u + ((⟪u, blockGradX Q (x k) (y k)⟫_ℝ +
          bregmanDivergence φ₁ u (x k) +
          α₁k k * ⟪u, seqExt (x 0) (x 0) x (k + 1) - x k⟫_ℝ : ℝ) : EReal))
          Set.univ (x (k + 1))) ∧
        (∀ k : ℕ, IsMinOn (fun v ↦ g v + ((⟪v, blockGradY Q (x (k + 1)) (y k)⟫_ℝ +
          bregmanDivergence φ₂ v (y k) +
          β₁k k * ⟪v, seqExt (y 0) (y 0) y (k + 1) - y k⟫_ℝ : ℝ) : EReal))
          Set.univ (y (k + 1))) := by
  rw [isTiBPALMSeq_iff]; simp only [le_refl, true_and, Set.mem_Icc, and_self, and_true]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun k ↦ ?_)
  · rw [show tiBPALMXSubObj f Q φ₁ (α₁k k) 0 (x k) (seqExt (x 0) (x 0) x (k + 1))
        (seqExt (x 0) (x 0) x k) (y k) = _ from
      funext fun u ↦ by rw [tiBPALMXSubObj_apply, zero_mul, add_zero]]
  · rw [show tiBPALMYSubObj g Q φ₂ (β₁k k) 0 (x (k + 1)) (y k) (seqExt (y 0) (y 0) y (k + 1))
        (seqExt (y 0) (y 0) y k) = _ from
      funext fun v ↦ by rw [tiBPALMYSubObj_apply, zero_mul, add_zero]]

/-- Remark 3.1(iii): setting `α₁k = β₁k = α₂k = β₂k = 0` reduces Algorithm 3.1 to BPALM. -/
theorem remark31_iii_bPALM_iff {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : ℕ → X} {y : ℕ → Y} :
    IsTiBPALMSeq f Q g φ₁ φ₂ 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x y ↔
      twoBlockMk (x 0) (y 0) ∈ effectiveDom (twoBlockObj f Q g) ∧
        (∀ k : ℕ, IsMinOn (fun u ↦ f u + ((⟪u, blockGradX Q (x k) (y k)⟫_ℝ +
          bregmanDivergence φ₁ u (x k) : ℝ) : EReal)) Set.univ (x (k + 1))) ∧
        (∀ k : ℕ, IsMinOn (fun v ↦ g v + ((⟪v, blockGradY Q (x (k + 1)) (y k)⟫_ℝ +
          bregmanDivergence φ₂ v (y k) : ℝ) : EReal)) Set.univ (y (k + 1))) := by
  rw [remark31_ii_iBPALM_iff]
  simp only [le_refl, true_and, Set.mem_Icc, and_self, implies_true, zero_mul, add_zero]

/-! ### Assumption 3.1 and counterexample to verbatim Eq. (2.5) -/

/-- Assumption 3.1(i): partial gradients `∇_x Q(·, y)` and `∇_y Q(x, ·)` are globally Lipschitz
with moduli `L₁ y` and `L₂ x`, respectively. -/
@[nolint defsWithUnderscore]
def HasBlockLipschitzGrad (Q : TwoBlockSpace X Y → ℝ) (L₁ : Y → ℝ) (L₂ : X → ℝ) : Prop :=
  (∀ y x₁ x₂, ‖blockGradX Q x₁ y - blockGradX Q x₂ y‖ ≤ L₁ y * ‖x₁ - x₂‖) ∧
    (∀ x y₁ y₂, ‖blockGradY Q x y₁ - blockGradY Q x y₂‖ ≤ L₂ x * ‖y₁ - y₂‖)
theorem hasBlockLipschitzGrad_def (Q : TwoBlockSpace X Y → ℝ) (L₁ : Y → ℝ) (L₂ : X → ℝ) :
    HasBlockLipschitzGrad Q L₁ L₂ =
      ((∀ y x₁ x₂, ‖blockGradX Q x₁ y - blockGradX Q x₂ y‖ ≤ L₁ y * ‖x₁ - x₂‖) ∧
        (∀ x y₁ y₂, ‖blockGradY Q x y₁ - blockGradY Q x y₂‖ ≤ L₂ x * ‖y₁ - y₂‖)) := by rfl
@[simp, grind =] theorem hasBlockLipschitzGrad_iff {Q : TwoBlockSpace X Y → ℝ}
    {L₁ : Y → ℝ} {L₂ : X → ℝ} : HasBlockLipschitzGrad Q L₁ L₂ ↔
      (∀ y x₁ x₂, ‖blockGradX Q x₁ y - blockGradX Q x₂ y‖ ≤ L₁ y * ‖x₁ - x₂‖) ∧
        (∀ x y₁ y₂, ‖blockGradY Q x y₁ - blockGradY Q x y₂‖ ≤ L₂ x * ‖y₁ - y₂‖) := by rfl
end SpecialCases

/-- Verbatim compiled Assumption 3.1(ii) Eq. (2.5): lower bounds `L₁⁻ ≤ L₁(y_k)`,
`L₂⁻ ≤ L₂(x_k)` together with unconstrained positive constants `L₁⁺ < θ₁`, `L₂⁺ < θ₂`. -/
@[nolint defsWithUnderscore]
def HasPaperModulusBounds {X Y : Type*} (L₁ : Y → ℝ) (L₂ : X → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ : ℝ) : Prop :=
  0 < L₁_plus ∧ 0 < L₂_plus ∧ (∀ k : ℕ, L₁_minus ≤ L₁ (y k)) ∧
    (∀ k : ℕ, L₂_minus ≤ L₂ (x k)) ∧ L₁_plus < θ₁ ∧ L₂_plus < θ₂
theorem hasPaperModulusBounds_def {X Y : Type*} (L₁ : Y → ℝ) (L₂ : X → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ : ℝ) :
    HasPaperModulusBounds L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ =
      (0 < L₁_plus ∧ 0 < L₂_plus ∧ (∀ k : ℕ, L₁_minus ≤ L₁ (y k)) ∧
        (∀ k : ℕ, L₂_minus ≤ L₂ (x k)) ∧ L₁_plus < θ₁ ∧ L₂_plus < θ₂) := by rfl
@[simp, grind =] theorem hasPaperModulusBounds_iff {X Y : Type*} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {x : ℕ → X} {y : ℕ → Y} {L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ : ℝ} :
    HasPaperModulusBounds L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ ↔
      0 < L₁_plus ∧ 0 < L₂_plus ∧ (∀ k : ℕ, L₁_minus ≤ L₁ (y k)) ∧
        (∀ k : ℕ, L₂_minus ≤ L₂ (x k)) ∧ L₁_plus < θ₁ ∧ L₂_plus < θ₂ := by rfl

/-- Repaired Assumption 3.1(ii): both lower and upper bounds `L₁⁻ ≤ L₁(y_k) ≤ L₁⁺ < θ₁` and
`L₂⁻ ≤ L₂(x_k) ≤ L₂⁺ < θ₂` along the iterates (needed for Eq. (3.9)–(3.10)). -/
@[nolint defsWithUnderscore]
def HasBoundedModuli {X Y : Type*} (L₁ : Y → ℝ) (L₂ : X → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ : ℝ) : Prop :=
  0 < L₁_plus ∧ 0 < L₂_plus ∧ (∀ k : ℕ, L₁_minus ≤ L₁ (y k) ∧ L₁ (y k) ≤ L₁_plus) ∧
    (∀ k : ℕ, L₂_minus ≤ L₂ (x k) ∧ L₂ (x k) ≤ L₂_plus) ∧ L₁_plus < θ₁ ∧ L₂_plus < θ₂
theorem hasBoundedModuli_def {X Y : Type*} (L₁ : Y → ℝ) (L₂ : X → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ : ℝ) :
    HasBoundedModuli L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ =
      (0 < L₁_plus ∧ 0 < L₂_plus ∧ (∀ k : ℕ, L₁_minus ≤ L₁ (y k) ∧ L₁ (y k) ≤ L₁_plus) ∧
        (∀ k : ℕ, L₂_minus ≤ L₂ (x k) ∧ L₂ (x k) ≤ L₂_plus) ∧
        L₁_plus < θ₁ ∧ L₂_plus < θ₂) := by rfl
@[simp, grind =] theorem hasBoundedModuli_iff {X Y : Type*} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {x : ℕ → X} {y : ℕ → Y} {L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ : ℝ} :
    HasBoundedModuli L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ ↔
      0 < L₁_plus ∧ 0 < L₂_plus ∧ (∀ k : ℕ, L₁_minus ≤ L₁ (y k) ∧ L₁ (y k) ≤ L₁_plus) ∧
        (∀ k : ℕ, L₂_minus ≤ L₂ (x k) ∧ L₂ (x k) ≤ L₂_plus) ∧
        L₁_plus < θ₁ ∧ L₂_plus < θ₂ := by rfl

/-- Counterexample showing that under verbatim compiled Assumption 3.1(ii) Eq. (2.5) (without
`L₁(y_k) ≤ L₁⁺`), Algorithm 3.1 can oscillate permanently with `‖z_{k+1} - z_k‖ = 2`, failing
both Lemma 3.1(ii) and global convergence. -/
theorem oscillatingBPALM_counterexample :
    ∃ (f : ℝ → EReal) (Q : TwoBlockSpace ℝ ℝ → ℝ) (g : ℝ → EReal)
      (φ₁ φ₂ : ℝ → ℝ) (L₁ L₂ : ℝ → ℝ) (x y : ℕ → ℝ),
      VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
      (∃ mf : ℝ, ∀ u, (mf : EReal) ≤ f u) ∧
      VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
      (∃ mg : ℝ, ∀ v, (mg : EReal) ≤ g v) ∧
      (∃ mL : ℝ, ∀ z, (mL : EReal) ≤ twoBlockObj f Q g z) ∧
      ContDiff ℝ 1 Q ∧
      (∀ s : Set (TwoBlockSpace ℝ ℝ), Bornology.IsBounded s →
        ∃ M > (0 : ℝ), ∀ z₁ ∈ s, ∀ z₂ ∈ s, ‖gradient Q z₁ - gradient Q z₂‖ ≤ M * ‖z₁ - z₂‖) ∧
      StrongConvexOn Set.univ 1 φ₁ ∧ ContDiff ℝ 1 φ₁ ∧
      StrongConvexOn Set.univ 1 φ₂ ∧ ContDiff ℝ 1 φ₂ ∧
      (∃ Lgradφ₁ Lgradφ₂ : ℝ, 0 < Lgradφ₁ ∧ 0 < Lgradφ₂ ∧
        (∀ u v : ℝ, ‖gradient φ₁ u - gradient φ₁ v‖ ≤ Lgradφ₁ * ‖u - v‖) ∧
        (∀ u v : ℝ, ‖gradient φ₂ u - gradient φ₂ v‖ ≤ Lgradφ₂ * ‖u - v‖)) ∧
      VariationalAnalysis.IsCoercive (twoBlockObj f Q g) ∧
      IsKLFunction (twoBlockObj f Q g) ∧
      HasBlockLipschitzGrad Q L₁ L₂ ∧
      HasPaperModulusBounds L₁ L₂ x y (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 ∧
      IsTiBPALMSeq f Q g φ₁ φ₂ 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x y ∧
      (∀ k : ℕ, ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖ = 2) ∧
      ¬ Tendsto (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖)
          atTop (𝓝 0) ∧
      ¬ ∃ zStar : TwoBlockSpace ℝ ℝ,
          Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) := by
  let f : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Icc (-1 : ℝ) 1)
  let Q : TwoBlockSpace ℝ ℝ → ℝ := fun z ↦ 2 * (twoBlockFst z) ^ 2
  let g : ℝ → EReal := fun v ↦ (((1 / 2 : ℝ) * v ^ 2 : ℝ) : EReal)
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  let L₁ : ℝ → ℝ := fun _ ↦ 4; let L₂ : ℝ → ℝ := fun _ ↦ 1
  let x : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k; let y : ℕ → ℝ := fun _ ↦ 0
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun u ↦ VariationalAnalysis.charIndicator_ne_bot _ u, 0, by
        dsimp [f]; rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]
        exact EReal.coe_ne_top 0⟩
  have hf_lsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_Icc
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_lsc : LowerSemicontinuous g :=
    (EReal.continuous_coe_iff.2 (continuous_const.mul (continuous_pow 2))).lowerSemicontinuous
  have hQ_c1 : ContDiff ℝ 1 Q :=
    contDiff_const.mul (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) : TwoBlockSpace ℝ ℝ →L[ℝ] ℝ × ℝ).contDiff).pow 2)
  have hφ_sc : StrongConvexOn Set.univ 1 φ := by
    rw [show φ = fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2 from funext fun t ↦ by simp [φ]]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  have hgradX : ∀ a b : ℝ, blockGradX Q a b = 4 * a := fun a b ↦ by
    rw [blockGradX_apply]
    have hd : HasDerivAt (fun x' : ℝ ↦ 2 * x' ^ 2) (4 * a) a := by
      convert (hasDerivAt_pow 2 a).const_mul (2 : ℝ) using 1; ring
    exact hd.hasGradientAt.gradient
  have hgradY : ∀ a b : ℝ, blockGradY Q a b = 0 := fun a b ↦ by
    rw [blockGradY_apply]; exact (hasDerivAt_const b (2 * a ^ 2)).hasGradientAt.gradient
  have hQ_lip_bdd : ∀ s : Set (TwoBlockSpace ℝ ℝ), Bornology.IsBounded s →
      ∃ M > (0 : ℝ), ∀ z₁ ∈ s, ∀ z₂ ∈ s,
        ‖gradient Q z₁ - gradient Q z₂‖ ≤ M * ‖z₁ - z₂‖ := fun _ _ ↦ by
    have hgradQ : ∀ z : TwoBlockSpace ℝ ℝ, gradient Q z = twoBlockMk (4 * twoBlockFst z) 0 := by
      intro z
      have hd : DifferentiableAt ℝ Q (twoBlockMk (twoBlockFst z) (twoBlockSnd z)) :=
        hQ_c1.differentiable one_ne_zero _
      have he := gradient_eq_twoBlockMk_blockGrad hd
      rw [twoBlockMk_eta] at he
      rw [he, hgradX, hgradY]
    refine ⟨4, by norm_num, fun z₁ _ z₂ _ ↦ ?_⟩
    rw [hgradQ z₁, hgradQ z₂, twoBlockMk_sub, sub_zero,
      show 4 * twoBlockFst z₁ - 4 * twoBlockFst z₂ = 4 * (twoBlockFst z₁ - twoBlockFst z₂) by ring]
    have hsq : ‖twoBlockMk (4 * (twoBlockFst z₁ - twoBlockFst z₂)) (0 : ℝ)‖ ^ 2 =
        16 * ‖twoBlockFst z₁ - twoBlockFst z₂‖ ^ 2 := by
      rw [norm_twoBlockMk_sq, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]; ring
    have hnorm : ‖twoBlockMk (4 * (twoBlockFst z₁ - twoBlockFst z₂)) (0 : ℝ)‖ =
        4 * ‖twoBlockFst z₁ - twoBlockFst z₂‖ := by
      have hdiff : (‖twoBlockMk (4 * (twoBlockFst z₁ - twoBlockFst z₂)) (0 : ℝ)‖ -
          4 * ‖twoBlockFst z₁ - twoBlockFst z₂‖) *
          (‖twoBlockMk (4 * (twoBlockFst z₁ - twoBlockFst z₂)) (0 : ℝ)‖ +
          4 * ‖twoBlockFst z₁ - twoBlockFst z₂‖) = 0 := by
        nlinarith [hsq]
      rcases mul_eq_zero.1 hdiff with h1 | h2
      · linarith
      · have := norm_nonneg (twoBlockMk (4 * (twoBlockFst z₁ - twoBlockFst z₂)) (0 : ℝ))
        have := norm_nonneg (twoBlockFst z₁ - twoBlockFst z₂)
        linarith
    rw [hnorm]
    have hfst := (norm_le_norm_twoBlockMk (twoBlockFst (z₁ - z₂)) (twoBlockSnd (z₁ - z₂))).1
    rw [twoBlockMk_eta, twoBlockFst_sub] at hfst
    linarith
  have hφ_lip : ∀ u v : ℝ, ‖gradient φ u - gradient φ v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    have hg : ∀ t : ℝ, gradient φ t = t := fun t ↦ by
      have hd : HasDerivAt φ t t := by
        convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
      exact hd.hasGradientAt.gradient
    rw [hg u, hg v, one_mul]
  have hmL : ∀ z : TwoBlockSpace ℝ ℝ, (0 : EReal) ≤ twoBlockObj f Q g z := fun z ↦ by
    rw [twoBlockObj_def]
    have hQ0 : (0 : EReal) ≤ (Q z : EReal) := EReal.coe_nonneg.2 (by dsimp [Q]; positivity)
    have hg0 : (0 : EReal) ≤ g (twoBlockSnd z) :=
      EReal.coe_nonneg.2 (mul_nonneg (by positivity) (sq_nonneg _))
    exact add_nonneg (add_nonneg (VariationalAnalysis.charIndicator_nonneg _ _) hQ0) hg0
  have hcoer : VariationalAnalysis.IsCoercive (twoBlockObj f Q g) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro M; refine ⟨Real.sqrt (max 0 (2 * M)), fun z hz ↦ ?_⟩
    have hsq_ge : 2 * M ≤ ‖z‖ ^ 2 := (le_max_right 0 (2 * M)).trans (by
      nlinarith [Real.sq_sqrt (le_max_left (0 : ℝ) (2 * M)),
        Real.sqrt_nonneg (max 0 (2 * M)), norm_nonneg z])
    have hnormz := norm_twoBlockSpace_sq z
    have hval : M ≤ Q z + (1 / 2 : ℝ) * (twoBlockSnd z) ^ 2 := by
      simp only [Q, Real.norm_eq_abs, sq_abs] at hnormz ⊢; linarith [sq_nonneg (twoBlockFst z)]
    rw [twoBlockObj_def]
    calc (M : EReal) ≤ ((Q z + (1 / 2 : ℝ) * (twoBlockSnd z) ^ 2 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 hval
      _ = (0 : EReal) + (Q z : EReal) + g (twoBlockSnd z) := by simp [g, EReal.coe_add]
      _ ≤ f (twoBlockFst z) + (Q z : EReal) + g (twoBlockSnd z) :=
          add_le_add (add_le_add (VariationalAnalysis.charIndicator_nonneg _ _) le_rfl) le_rfl
  have hL_kl : IsKLFunction (twoBlockObj f Q g) := by
    have hL_prop : VariationalAnalysis.IsProperPotential (twoBlockObj f Q g) :=
      ⟨fun z hb ↦ absurd (le_bot_iff.1 (hb ▸ hmL z)) (EReal.coe_ne_bot 0),
        twoBlockMk 0 0, by
          rw [twoBlockObj_mk]
          dsimp [f, Q, g]
          rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]
          norm_num⟩
    have hL_lsc : LowerSemicontinuous (twoBlockObj f Q g) := by
      have hL_eq : twoBlockObj f Q g = fun z : TwoBlockSpace ℝ ℝ ↦
          f (twoBlockFst z) + ((Q z + (1 / 2 : ℝ) * (twoBlockSnd z) ^ 2 : ℝ) : EReal) :=
        funext fun z ↦ by
          rw [twoBlockObj_apply, EReal.coe_add, add_assoc]
      rw [hL_eq]
      exact lowerSemicontinuous_add_coe (hf_lsc.comp continuous_twoBlockFst)
        (hQ_c1.continuous.add (continuous_const.mul ((continuous_twoBlockSnd).pow 2)))
    rw [isKLFunction_iff_isSubdiffKLFun hL_prop hL_lsc]
    let e : (Fin 2 → ℝ) ≃L[ℝ] TwoBlockSpace ℝ ℝ :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun w ↦ twoBlockMk (w 0) (w 1)
          invFun := fun z ↦ ![twoBlockFst z, twoBlockSnd z]
          left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun z ↦ by simp
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by apply twoBlockSpace_ext <;> rfl }
    refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
    let S : Set (Fin 2 → ℝ) :=
      {w | 0 ≤ MvPolynomial.eval w (MvPolynomial.X 0 + MvPolynomial.C 1)} ∩
        {w | 0 ≤ MvPolynomial.eval w (MvPolynomial.C 1 - MvPolynomial.X 0)}
    have hS : TauCeti.IsSemialgebraic S :=
      (TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_nonneg _)
    let P : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (1 / 2) * MvPolynomial.X 1 ^ 2
    have hcomp : twoBlockObj f Q g ∘ e = fun w : Fin 2 → ℝ ↦
        VariationalAnalysis.charIndicator S w + (MvPolynomial.eval w P : EReal) := by
      ext w
      have hwS : w ∈ S ↔ w 0 ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [S, mem_inter_iff, mem_ofPred_eq, map_add, map_sub, MvPolynomial.eval_X,
          MvPolynomial.eval_C, sub_nonneg, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
      have hchar : f (twoBlockFst (e w)) = VariationalAnalysis.charIndicator S w := by
        have hf0 : f (twoBlockFst (e w)) =
            VariationalAnalysis.charIndicator (Set.Icc (-1 : ℝ) 1) (w 0) := rfl
        rw [hf0]
        by_cases hmem : w ∈ S
        · rw [VariationalAnalysis.charIndicator_of_mem hmem,
            VariationalAnalysis.charIndicator_of_mem (hwS.1 hmem)]
        · rw [VariationalAnalysis.charIndicator_of_notMem hmem,
            VariationalAnalysis.charIndicator_of_notMem (mt hwS.2 hmem)]
      simp only [Function.comp_apply, twoBlockObj_apply, hchar]
      rw [add_assoc]
      congr 1
      simp only [Q, g, P, e, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        ← EReal.coe_add]
      rfl
    rw [hcomp]
    exact VariationalAnalysis.isSemialgebraicEReal_add
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator hS)
      (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P)
  have hbreg : ∀ u v : ℝ, bregmanDivergence φ u v = (1 / 2 : ℝ) * (u - v) ^ 2 := fun u v ↦ by
    rw [show φ = fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2 from funext fun t ↦ by simp [φ],
      bregmanDivergence_half_norm_sq]; simp
  have hseq : IsTiBPALMSeq f Q g φ φ 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x y := by
    rw [remark31_iii_bPALM_iff]
    refine ⟨?_, fun k ↦ isMinOn_univ_iff.2 fun u ↦ ?_, fun k ↦ isMinOn_univ_iff.2 fun v ↦ ?_⟩
    · rw [mem_effectiveDom_iff, twoBlockObj_mk,
        show f (x 0) = 0 from VariationalAnalysis.charIndicator_of_mem (by norm_num [x]), zero_add,
        show g (y 0) = ((0 : ℝ) : EReal) by simp [g, y], ← EReal.coe_add]
      exact EReal.coe_lt_top _
    · have hx_mem : x (k + 1) ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;> simp [x, h]
      have hx_sq : x k ^ 2 = 1 := by rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [x, h]
      have hx_next : x (k + 1) = -x k := by simp [x, pow_succ]
      dsimp only [f]; rw [VariationalAnalysis.charIndicator_of_mem hx_mem, zero_add]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, EReal.coe_le_coe_iff,
          hgradX, hbreg, hbreg, RCLike.inner_apply, RCLike.inner_apply, hx_next]
        simp only [conj_trivial]
        have hxk_prod : -1 ≤ x k * u := by
          rcases neg_one_pow_eq_or ℝ k with h | h
          · simp only [x, h, one_mul]; exact hu.1
          · simp only [x, h, neg_one_mul]; linarith [hu.2]
        nlinarith [sq_nonneg (u + x k), hu.1, hu.2]
      · rw [VariationalAnalysis.charIndicator_of_notMem hu, EReal.top_add_coe]; exact le_top
    · dsimp only [g, y]
      rw [hgradY, hbreg, hbreg, RCLike.inner_apply, RCLike.inner_apply,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [conj_trivial]; nlinarith [sq_nonneg v]
  have hstep : ∀ k : ℕ, ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖ = 2 := by
    intro k; have hsq : ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖ ^ 2 = 4 := by
      rw [twoBlockMk_sub, norm_twoBlockMk_sq]
      simp only [y, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      have hx_sq : x k ^ 2 = 1 := by rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [x, h]
      rw [show x (k + 1) = -x k by simp [x, pow_succ]]; nlinarith
    nlinarith [norm_nonneg (twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k))]
  have hnot0 : ¬ Tendsto (fun k : ℕ ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) -
      twoBlockMk (x k) (y k)‖) atTop (𝓝 0) := fun h ↦ by
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun k ↦ (hstep k).symm) h
    norm_num at h20
  have hnotconv : ¬ ∃ zStar : TwoBlockSpace ℝ ℝ,
      Tendsto (fun k : ℕ ↦ twoBlockMk (x k) (y k)) atTop (𝓝 zStar) := fun ⟨zStar, hzStar⟩ ↦
    hnot0 (by simpa [sub_self, norm_zero] using
      ((hzStar.comp (tendsto_add_atTop_nat 1)).sub hzStar).norm)
  have hlip : HasBlockLipschitzGrad Q L₁ L₂ := hasBlockLipschitzGrad_iff.2
    ⟨fun _ x₁ x₂ ↦ by
      rw [hgradX, hgradX, ← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)],
     fun _ y₁ y₂ ↦ by
      rw [hgradY, hgradY, sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _)⟩
  exact ⟨f, Q, g, φ, φ, L₁, L₂, x, y,
    hf_prop, hf_lsc, ⟨0, fun u ↦ VariationalAnalysis.charIndicator_nonneg _ u⟩,
    hg_prop, hg_lsc, ⟨0, fun v ↦ EReal.coe_le_coe_iff.2 (by positivity)⟩,
    ⟨0, hmL⟩, hQ_c1, hQ_lip_bdd, hφ_sc, contDiff_const.mul (contDiff_id.pow 2),
    hφ_sc, contDiff_const.mul (contDiff_id.pow 2), ⟨1, 1, one_pos, one_pos, hφ_lip, hφ_lip⟩,
    hcoer, hL_kl, hlip,
    hasPaperModulusBounds_iff.2 ⟨by norm_num, by norm_num, fun _ ↦ by norm_num [L₁],
      fun _ ↦ by norm_num [L₂], by norm_num, by norm_num⟩,
    hseq, hstep, hnot0, hnotconv⟩

end Papers.arxiv_2306_07614
end
end
