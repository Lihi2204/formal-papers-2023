module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James K. Alcala, Yat Tin Chow, Mahesh
   Sunkula, "Moving Anchor Extragradient Methods For Smooth Structured Minimax Problems",
   arXiv:2308.12359v3, https://arxiv.org/abs/2308.12359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_12359/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Saddle-Point Preliminaries, Moving-Anchor Weights, and Benchmark Saddle Functions

Coordinate-free saddle-point optimization foundations on real inner product and Hilbert spaces for
moving-anchor extragradient methods (`arXiv:2308.12359v3`):

- Convex-concave functions (`IsConvexConcave`) and global saddle points (`IsSaddlePoint`) on the
  Euclidean product `WithLp 2 (X × Y)`, bridged to `IsSaddlePointOn`.
- The isometric reflection `saddleFlip`, the saddle operator `saddleOp`, the squared-gradient
  Hamiltonian `hamiltonian`, norm preservation `‖saddleOp L z‖ = ‖gradient L z‖`, coordinate-free
  `R`-smoothness (`IsSmoothSaddle`), Rockafellar's monotonicity theorem for convex-concave saddle
  operators, the first-order stationarity characterization of saddle points, and the operator zero
  set `zeroSetOp`.
- Single-valued `ρ`-comonotonicity (`IsComonotone`), unifying cocoercivity (`ρ > 0`), monotonicity
  (`ρ = 0`), and negative comonotonicity (`ρ < 0`), bridged to `IsMonotoneOperator`,
  `IsCocoercive`, and `MonotoneOperator.IsSetCohypomonotone`.
- The `(1 + δ)` squared-norm Cauchy–Schwarz / Young inequality (`norm_sub_sq_le_one_add_mul`), the
  moving-anchor weight recurrence `cSeq`, its asymptotic limit `cInf`, the anchor step-gain
  schedule `anchorGamma`, Lyapunov anchor-step cancellation, and concrete summable schedules
  (`geomDelta`).
- Concrete planar benchmark saddle functions (`almostBilinear` and `negComonotoneQuad`), including
  exact smoothness, comonotonicity, saddle-point uniqueness, and separation of negative
  comonotonicity from convexity-concavity and monotonicity.

## Main declarations

- **Saddle functions and saddle points**: `IsConvexConcave`, `IsSaddlePoint`,
  `isSaddlePoint_iff_isSaddlePointOn`.
- **Saddle operator, smoothness, and monotonicity**: `saddleFlip`, `saddleOp`, `hamiltonian`,
  `norm_saddleOp_eq_norm_gradient`, `hamiltonian_eq_norm_saddleOp_sq`, `IsSmoothSaddle`,
  `isSmoothSaddle_iff_lipschitz_saddleOp`, `isMonotoneOperator_saddleOp`,
  `isSaddlePoint_iff_saddleOp_eq_zero`, `zeroSetOp`.
- **Comonotonicity**: `IsComonotone`, `isComonotone_zero_iff`, `isComonotone_iff_isCocoercive`,
  `isComonotone_iff_isSetCohypomonotone`, `IsComonotone.mono`.
- **Moving-anchor weights and inequalities**: `norm_sub_sq_le_one_add_mul`, `cSeq`, `anchorGamma`,
  `cInf`, `tendsto_cSeq_cInf`, `cInf_le_cSeq`, `cInf_pos`, `geomDelta`,
  `summable_log_one_add_geomDelta`.
- **Benchmark saddle functions**: `almostBilinear`, `isConvexConcave_almostBilinear`,
  `isSmoothSaddle_almostBilinear`, `isSaddlePoint_almostBilinear_iff`, `negComonotoneQuad`,
  `isSmoothSaddle_negComonotoneQuad`, `isComonotone_saddleOp_negComonotoneQuad`,
  `not_isConvexConcave_negComonotoneQuad_example`,
  `not_isMonotoneOperator_saddleOp_negComonotoneQuad_example`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`):

- Section 1 (line 73): `hamiltonian`, `hamiltonian_eq_norm_saddleOp_sq`.
- Section 2.3 (lines 129–153): `IsConvexConcave`, `IsSaddlePoint`, `saddleFlip`, `saddleOp`,
  `norm_saddleOp_eq_norm_gradient`, `IsSmoothSaddle`, `isSmoothSaddle_iff_lipschitz_saddleOp`,
  `isMonotoneOperator_saddleOp`, `isSaddlePoint_iff_saddleOp_eq_zero`, `IsComonotone`.
- Sections 4–5 (lines 250–260, 338–356, 467–477, 535–559): `norm_sub_sq_le_one_add_mul`, `cSeq`,
  `anchorGamma`, `cInf`, `tendsto_cSeq_cInf`, `cInf_le_cSeq`, `zeroSetOp`.
- Numerical experiments section (lines 705–707, 753–755; compiled as Section 6): `almostBilinear`,
  `negComonotoneQuad`, and their smoothness, comonotonicity, saddle-point, and
  nonconvex-nonconcave separation theorems.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2308_12359

/-! ### Saddle functions, convexity-concavity, and saddle points -/

section SaddlePoint

private lemma toLp_fst_snd {X Y : Type*} (z : WithLp 2 (X × Y)) :
    WithLp.toLp 2 (z.fst, z.snd) = z := by
  apply WithLp.ofLp_injective 2
  ext <;> rfl

section ConvexConcave

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A function `L : WithLp 2 (X × Y) → ℝ` is convex-concave if `x ↦ L (x, y)` is convex on
`Set.univ` for every fixed `y : Y` and `y ↦ L (x, y)` is concave on `Set.univ` for every fixed
`x : X`. -/
def IsConvexConcave (L : WithLp 2 (X × Y) → ℝ) : Prop :=
  (∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ L (WithLp.toLp 2 (x, y)))) ∧
    ∀ x : X, ConcaveOn ℝ Set.univ (fun y : Y ↦ L (WithLp.toLp 2 (x, y)))

/-- Definitional unfolding of `IsConvexConcave`. -/
theorem isConvexConcave_def (L : WithLp 2 (X × Y) → ℝ) :
    IsConvexConcave L =
      ((∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ L (WithLp.toLp 2 (x, y)))) ∧
        ∀ x : X, ConcaveOn ℝ Set.univ (fun y : Y ↦ L (WithLp.toLp 2 (x, y)))) :=
  rfl

/-- Characterization of `IsConvexConcave` via coordinatewise convexity in the first argument and
concavity in the second argument. -/
@[simp, grind =]
theorem isConvexConcave_iff {L : WithLp 2 (X × Y) → ℝ} :
    IsConvexConcave L ↔
      (∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ L (WithLp.toLp 2 (x, y)))) ∧
        ∀ x : X, ConcaveOn ℝ Set.univ (fun y : Y ↦ L (WithLp.toLp 2 (x, y))) :=
  Iff.rfl

/-- Convexity of `x ↦ L (x, y)` for a convex-concave function `L`. -/
theorem IsConvexConcave.convexOn_fst {L : WithLp 2 (X × Y) → ℝ} (hL : IsConvexConcave L)
    (y : Y) : ConvexOn ℝ Set.univ (fun x : X ↦ L (WithLp.toLp 2 (x, y))) :=
  hL.1 y

/-- Concavity of `y ↦ L (x, y)` for a convex-concave function `L`. -/
theorem IsConvexConcave.concaveOn_snd {L : WithLp 2 (X × Y) → ℝ} (hL : IsConvexConcave L)
    (x : X) : ConcaveOn ℝ Set.univ (fun y : Y ↦ L (WithLp.toLp 2 (x, y))) :=
  hL.2 x

/-- Convexity of `y ↦ -L (x, y)` for a convex-concave function `L`. -/
theorem IsConvexConcave.convexOn_neg_snd {L : WithLp 2 (X × Y) → ℝ} (hL : IsConvexConcave L)
    (x : X) : ConvexOn ℝ Set.univ (fun y : Y ↦ -L (WithLp.toLp 2 (x, y))) :=
  neg_convexOn_iff.2 (hL.2 x)

end ConvexConcave

section SaddlePointDefs

variable {X Y : Type*}

/-- A point `zStar : WithLp 2 (X × Y)` is a global saddle point of `L : WithLp 2 (X × Y) → ℝ` if
`L (zStar.fst, y) ≤ L zStar ≤ L (x, zStar.snd)` for all `x : X` and `y : Y`. -/
def IsSaddlePoint (L : WithLp 2 (X × Y) → ℝ) (zStar : WithLp 2 (X × Y)) : Prop :=
  ∀ (x : X) (y : Y),
    L (WithLp.toLp 2 (zStar.fst, y)) ≤ L zStar ∧ L zStar ≤ L (WithLp.toLp 2 (x, zStar.snd))

/-- Definitional unfolding of `IsSaddlePoint`. -/
theorem isSaddlePoint_def (L : WithLp 2 (X × Y) → ℝ) (zStar : WithLp 2 (X × Y)) :
    IsSaddlePoint L zStar =
      ∀ (x : X) (y : Y),
        L (WithLp.toLp 2 (zStar.fst, y)) ≤ L zStar ∧ L zStar ≤ L (WithLp.toLp 2 (x, zStar.snd)) :=
  rfl

/-- Unfolding characterization of `IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)} :
    IsSaddlePoint L zStar ↔
      ∀ (x : X) (y : Y),
        L (WithLp.toLp 2 (zStar.fst, y)) ≤ L zStar ∧ L zStar ≤ L (WithLp.toLp 2 (x, zStar.snd)) :=
  Iff.rfl

/-- At a saddle point `zStar`, `zStar.snd` maximizes `y ↦ L (zStar.fst, y)`. -/
theorem IsSaddlePoint.le_of_snd {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hz : IsSaddlePoint L zStar) (y : Y) :
    L (WithLp.toLp 2 (zStar.fst, y)) ≤ L zStar :=
  (hz zStar.fst y).1

/-- At a saddle point `zStar`, `zStar.fst` minimizes `x ↦ L (x, zStar.snd)`. -/
theorem IsSaddlePoint.le_of_fst {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hz : IsSaddlePoint L zStar) (x : X) :
    L zStar ≤ L (WithLp.toLp 2 (x, zStar.snd)) :=
  (hz x zStar.snd).2

/-- Equivalence between `IsSaddlePoint` on `WithLp 2 (X × Y)` and `IsSaddlePointOn Set.univ
Set.univ` for the curried objective `(x, y) ↦ L (x, y)`. -/
theorem isSaddlePoint_iff_isSaddlePointOn {L : WithLp 2 (X × Y) → ℝ}
    {zStar : WithLp 2 (X × Y)} :
    IsSaddlePoint L zStar ↔
      IsSaddlePointOn Set.univ Set.univ (fun x y ↦ L (WithLp.toLp 2 (x, y)))
        zStar.fst zStar.snd := by
  constructor
  · intro h x _ y _
    exact (h x y).1.trans (h x y).2
  · intro h x y
    refine ⟨?_, ?_⟩
    · simpa only [toLp_fst_snd] using h zStar.fst trivial y trivial
    · simpa only [toLp_fst_snd] using h x trivial zStar.snd trivial

end SaddlePointDefs

end SaddlePoint

/-! ### Reflection equivalence, saddle operator, Hamiltonian, smoothness, and monotonicity -/

section SaddleOperator

section Flip

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The linear isometric reflection `(x, y) ↦ (x, -y)` on `WithLp 2 (X × Y)` relating the joint
gradient `∇ L` and the saddle operator `G_L = (∇_x L, -∇_y L)`. -/
def saddleFlip : WithLp 2 (X × Y) ≃ₗᵢ[ℝ] WithLp 2 (X × Y) where
  toFun z := WithLp.toLp 2 (z.fst, -z.snd)
  invFun z := WithLp.toLp 2 (z.fst, -z.snd)
  left_inv z := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_add' z₁ z₂ := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [add_comm]
  map_smul' c z := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  norm_map' z := by
    change ‖WithLp.toLp 2 (z.fst, -z.snd)‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (z.fst, -z.snd)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Definitional evaluation formula for `saddleFlip`. -/
theorem saddleFlip_def (z : WithLp 2 (X × Y)) :
    saddleFlip z = WithLp.toLp 2 (z.fst, -z.snd) :=
  rfl

/-- Explicit action of `saddleFlip` on `WithLp 2 (X × Y)`. -/
theorem saddleFlip_apply (z : WithLp 2 (X × Y)) :
    saddleFlip z = WithLp.toLp 2 (z.fst, -z.snd) :=
  rfl

/-- First coordinate of `saddleFlip z`. -/
@[simp, grind =]
theorem saddleFlip_fst (z : WithLp 2 (X × Y)) :
    (saddleFlip z).fst = z.fst :=
  rfl

/-- Second coordinate of `saddleFlip z`. -/
@[simp, grind =]
theorem saddleFlip_snd (z : WithLp 2 (X × Y)) :
    (saddleFlip z).snd = -z.snd :=
  rfl

/-- `saddleFlip` is self-inverse as a linear isometry equivalence. -/
@[simp, grind =]
theorem saddleFlip_symm :
    (saddleFlip (X := X) (Y := Y)).symm = saddleFlip :=
  rfl

/-- Involution property `saddleFlip (saddleFlip z) = z`. -/
@[simp, grind =]
theorem saddleFlip_saddleFlip (z : WithLp 2 (X × Y)) :
    saddleFlip (saddleFlip z) = z :=
  saddleFlip.apply_symm_apply z

private def inlCLM : X →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ X Y)

private def inrCLM : Y →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ X Y)

private lemma hasFDerivAt_toLp_left (x : X) (y : Y) :
    HasFDerivAt (fun x' : X ↦ WithLp.toLp 2 (x', y)) inlCLM x := by
  have heq : (fun x' : X ↦ WithLp.toLp 2 (x', y)) =
      fun x' : X ↦ inlCLM x' + WithLp.toLp 2 ((0 : X), y) := by
    ext x'
    apply WithLp.ofLp_injective 2
    ext <;> simp [inlCLM]
  rw [heq]
  exact inlCLM.hasFDerivAt.add_const _

private lemma hasFDerivAt_toLp_right (x : X) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ WithLp.toLp 2 (x, y')) inrCLM y := by
  have heq : (fun y' : Y ↦ WithLp.toLp 2 (x, y')) =
      fun y' : Y ↦ inrCLM y' + WithLp.toLp 2 (x, (0 : Y)) := by
    ext y'
    apply WithLp.ofLp_injective 2
    ext <;> simp [inrCLM]
  rw [heq]
  exact inrCLM.hasFDerivAt.add_const _

private lemma differentiableAt_partial_fst {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    DifferentiableAt ℝ (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd))) z.fst := by
  have hL' : DifferentiableAt ℝ L (WithLp.toLp 2 (z.fst, z.snd)) := by
    rwa [toLp_fst_snd]
  exact (hL'.hasFDerivAt.comp z.fst (hasFDerivAt_toLp_left z.fst z.snd)).differentiableAt

private lemma differentiableAt_partial_snd {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    DifferentiableAt ℝ (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y))) z.snd := by
  have hL' : DifferentiableAt ℝ L (WithLp.toLp 2 (z.fst, z.snd)) := by
    rwa [toLp_fst_snd]
  exact (hL'.hasFDerivAt.comp z.snd (hasFDerivAt_toLp_right z.fst z.snd)).differentiableAt

end Flip

section HilbertSaddle

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The saddle operator `G_L(x, y) = (∇_x L(x, y), -∇_y L(x, y))` associated with a function
`L : WithLp 2 (X × Y) → ℝ` on the Hilbert product `WithLp 2 (X × Y)`. -/
def saddleOp (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  WithLp.toLp 2
    (gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd))) z.fst,
      -gradient (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y))) z.snd)

/-- Definitional unfolding of `saddleOp`. -/
theorem saddleOp_def (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    saddleOp L z =
      WithLp.toLp 2
        (gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd))) z.fst,
          -gradient (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y))) z.snd) :=
  rfl

/-- First block component `(saddleOp L z).fst = ∇_x L(x, y)` of the saddle operator. -/
@[simp, grind =]
theorem saddleOp_fst (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    (saddleOp L z).fst = gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd))) z.fst :=
  rfl

/-- Second block component `(saddleOp L z).snd = -∇_y L(x, y)` of the saddle operator. -/
@[simp, grind =]
theorem saddleOp_snd (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    (saddleOp L z).snd = -gradient (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y))) z.snd :=
  rfl

private lemma hasFDerivAt_innerSL_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  (hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).congr_fderiv (by ext v; simp)

private lemma gradient_eq_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E}
    (hf : HasFDerivAt f (innerSL ℝ g) x) :
    gradient f x = g := by
  have hg : HasGradientAt f g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hf.congr_fderiv (by ext v; simp)
  exact hg.gradient

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma hasFDerivAt_withLp_prod_of_partials {L : WithLp 2 (X × Y) → ℝ}
    {z : WithLp 2 (X × Y)} {g₁ : X} {g₂ : Y} (hL : DifferentiableAt ℝ L z)
    (hf₁ : HasFDerivAt (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd))) (innerSL ℝ g₁) z.fst)
    (hf₂ : HasFDerivAt (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y))) (innerSL ℝ g₂) z.snd) :
    HasFDerivAt L (innerSL ℝ (WithLp.toLp 2 (g₁, g₂))) z := by
  have hL' : HasFDerivAt L (fderiv ℝ L z) (WithLp.toLp 2 (z.fst, z.snd)) := by
    rw [toLp_fst_snd]
    exact hL.hasFDerivAt
  have hc₁ : HasFDerivAt (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd)))
      ((fderiv ℝ L z).comp inlCLM) z.fst :=
    hL'.comp z.fst (hasFDerivAt_toLp_left z.fst z.snd)
  have hc₂ : HasFDerivAt (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y)))
      ((fderiv ℝ L z).comp inrCLM) z.snd :=
    hL'.comp z.snd (hasFDerivAt_toLp_right z.fst z.snd)
  have heq₁ : (fderiv ℝ L z).comp inlCLM = innerSL ℝ g₁ := hc₁.unique hf₁
  have heq₂ : (fderiv ℝ L z).comp inrCLM = innerSL ℝ g₂ := hc₂.unique hf₂
  have hf_eq : fderiv ℝ L z = innerSL ℝ (WithLp.toLp 2 (g₁, g₂)) := by
    ext v
    have hv : v = inlCLM v.fst + inrCLM v.snd := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [inlCLM, inrCLM]
    conv_lhs => rw [hv]
    rw [map_add]
    change ((fderiv ℝ L z).comp inlCLM) v.fst + ((fderiv ℝ L z).comp inrCLM) v.snd = _
    rw [heq₁, heq₂]
    simp only [innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  exact hf_eq ▸ hL.hasFDerivAt

/-- Whenever `L` is Fréchet differentiable at `z`, its joint gradient decomposes into its partial
gradients along `X` and `Y`. -/
theorem gradient_eq_toLp_partials {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    gradient L z =
      WithLp.toLp 2
        (gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z.snd))) z.fst,
          gradient (fun y : Y ↦ L (WithLp.toLp 2 (z.fst, y))) z.snd) := by
  have hf₁ := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_fst hL)
  have hf₂ := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_snd hL)
  exact gradient_eq_of_hasFDerivAt_innerSL
    (hasFDerivAt_withLp_prod_of_partials hL hf₁ hf₂)

/-- Whenever `L` is differentiable at `z`, `saddleOp L z = saddleFlip (gradient L z)`. -/
theorem saddleOp_eq_saddleFlip_gradient {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    saddleOp L z = saddleFlip (gradient L z) := by
  rw [gradient_eq_toLp_partials hL, saddleFlip_apply, saddleOp_def]
  rfl

/-- Whenever `L` is differentiable at `z`, `gradient L z = saddleFlip (saddleOp L z)`. -/
theorem gradient_eq_saddleFlip_saddleOp {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    gradient L z = saddleFlip (saddleOp L z) := by
  rw [saddleOp_eq_saddleFlip_gradient hL, saddleFlip_saddleFlip]

/-- Whenever `L` is differentiable at `z`, its Fréchet derivative is represented via Riesz duality
by `saddleFlip (saddleOp L z)`. -/
theorem hasFDerivAt_saddleFlip_saddleOp {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    HasFDerivAt L (innerSL ℝ (saddleFlip (saddleOp L z))) z := by
  rw [← gradient_eq_saddleFlip_saddleOp hL]
  exact hasFDerivAt_innerSL_of_differentiableAt hL

/-- Norm preservation between the saddle operator and the joint gradient:
`‖saddleOp L z‖ = ‖gradient L z‖` whenever `L` is differentiable at `z`. -/
theorem norm_saddleOp_eq_norm_gradient {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    ‖saddleOp L z‖ = ‖gradient L z‖ := by
  rw [saddleOp_eq_saddleFlip_gradient hL, LinearIsometryEquiv.norm_map]

/-- If `L` has Fréchet derivative `innerSL ℝ g` at `z`, then `saddleOp L z = saddleFlip g`. -/
theorem saddleOp_eq_of_hasFDerivAt {L : WithLp 2 (X × Y) → ℝ} {g z : WithLp 2 (X × Y)}
    (hL : HasFDerivAt L (innerSL ℝ g) z) :
    saddleOp L z = saddleFlip g := by
  rw [saddleOp_eq_saddleFlip_gradient hL.differentiableAt, gradient_eq_of_hasFDerivAt_innerSL hL]

/-- The squared-gradient Hamiltonian `Ham_L(z) = ‖∇ L(z)‖ ^ 2` of a saddle objective `L` on
`WithLp 2 (X × Y)`. -/
def hamiltonian (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : ℝ :=
  ‖gradient L z‖ ^ 2

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (L : WithLp 2 (X × Y) → ℝ) :
    hamiltonian L = fun z ↦ ‖gradient L z‖ ^ 2 :=
  rfl

/-- Pointwise formula `hamiltonian L z = ‖gradient L z‖ ^ 2`. -/
@[simp, grind =]
theorem hamiltonian_apply (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    hamiltonian L z = ‖gradient L z‖ ^ 2 :=
  rfl

/-- Nonnegativity of `hamiltonian L z`. -/
theorem hamiltonian_nonneg (L : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    0 ≤ hamiltonian L z :=
  sq_nonneg _

/-- Whenever `L` is differentiable at `z`, `hamiltonian L z = ‖saddleOp L z‖ ^ 2`. -/
theorem hamiltonian_eq_norm_saddleOp_sq {L : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)}
    (hL : DifferentiableAt ℝ L z) :
    hamiltonian L z = ‖saddleOp L z‖ ^ 2 := by
  rw [hamiltonian_apply, norm_saddleOp_eq_norm_gradient hL]

/-- Coordinate-free `R`-smoothness of a saddle function `L : WithLp 2 (X × Y) → ℝ`, defined as
`TauCeti.HasLipschitzGrad R L (gradient L)`. -/
def IsSmoothSaddle (R : ℝ) (L : WithLp 2 (X × Y) → ℝ) : Prop :=
  TauCeti.HasLipschitzGrad R L (gradient L)

/-- Definitional unfolding of `IsSmoothSaddle`. -/
theorem isSmoothSaddle_def (R : ℝ) (L : WithLp 2 (X × Y) → ℝ) :
    IsSmoothSaddle R L = TauCeti.HasLipschitzGrad R L (gradient L) :=
  rfl

/-- Unfolding characterization of `IsSmoothSaddle` via `TauCeti.HasLipschitzGrad`. -/
@[simp, grind =]
theorem isSmoothSaddle_iff {R : ℝ} {L : WithLp 2 (X × Y) → ℝ} :
    IsSmoothSaddle R L ↔ TauCeti.HasLipschitzGrad R L (gradient L) :=
  Iff.rfl

/-- Equivalence between `IsSmoothSaddle R L` (`TauCeti.HasLipschitzGrad R L (gradient L)`) and
global differentiability of `L` with `R`-Lipschitz saddle operator `saddleOp L` (`0 ≤ R`). -/
theorem isSmoothSaddle_iff_lipschitz_saddleOp {R : ℝ} {L : WithLp 2 (X × Y) → ℝ} :
    IsSmoothSaddle R L ↔
      0 ≤ R ∧ Differentiable ℝ L ∧
        ∀ z₁ z₂ : WithLp 2 (X × Y), ‖saddleOp L z₁ - saddleOp L z₂‖ ≤ R * ‖z₁ - z₂‖ := by
  rw [isSmoothSaddle_iff, TauCeti.hasLipschitzGrad_iff]
  constructor
  · rintro ⟨hR, hfd, hlip⟩
    have hd : Differentiable ℝ L := fun z ↦ (hfd z).differentiableAt
    refine ⟨hR, hd, fun z₁ z₂ ↦ ?_⟩
    rw [saddleOp_eq_saddleFlip_gradient (hd z₁), saddleOp_eq_saddleFlip_gradient (hd z₂),
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact hlip z₁ z₂
  · rintro ⟨hR, hd, hlip⟩
    refine ⟨hR, fun z ↦ hasFDerivAt_innerSL_of_differentiableAt (hd z), fun z₁ z₂ ↦ ?_⟩
    rw [gradient_eq_saddleFlip_saddleOp (hd z₁), gradient_eq_saddleFlip_saddleOp (hd z₂),
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact hlip z₁ z₂

/-- Constructing `IsSmoothSaddle R L` from any explicit `R`-Lipschitz gradient field `g`. -/
theorem isSmoothSaddle_of_hasLipschitzGrad {R : ℝ} {L : WithLp 2 (X × Y) → ℝ}
    {g : WithLp 2 (X × Y) → WithLp 2 (X × Y)} (h : TauCeti.HasLipschitzGrad R L g) :
    IsSmoothSaddle R L := by
  have hg : gradient L = g := funext fun z ↦ gradient_eq_of_hasFDerivAt_innerSL (h.hasFDerivAt z)
  rwa [isSmoothSaddle_iff, hg]

/-- Nonnegativity of the smoothness constant `R` for an `R`-smooth saddle function. -/
theorem IsSmoothSaddle.nonneg {R : ℝ} {L : WithLp 2 (X × Y) → ℝ} (h : IsSmoothSaddle R L) :
    0 ≤ R :=
  h.1

/-- Global Fréchet differentiability of an `R`-smooth saddle function. -/
theorem IsSmoothSaddle.differentiable {R : ℝ} {L : WithLp 2 (X × Y) → ℝ}
    (h : IsSmoothSaddle R L) : Differentiable ℝ L :=
  fun z ↦ (h.hasFDerivAt z).differentiableAt

/-- Global `R`-Lipschitz bound for `gradient L` under `IsSmoothSaddle R L`. -/
theorem IsSmoothSaddle.lipschitz_gradient {R : ℝ} {L : WithLp 2 (X × Y) → ℝ}
    (h : IsSmoothSaddle R L) (z₁ z₂ : WithLp 2 (X × Y)) :
    ‖gradient L z₁ - gradient L z₂‖ ≤ R * ‖z₁ - z₂‖ :=
  h.2.2 z₁ z₂

/-- Global `R`-Lipschitz bound for `saddleOp L` under `IsSmoothSaddle R L`. -/
theorem IsSmoothSaddle.lipschitz_saddleOp {R : ℝ} {L : WithLp 2 (X × Y) → ℝ}
    (h : IsSmoothSaddle R L) (z₁ z₂ : WithLp 2 (X × Y)) :
    ‖saddleOp L z₁ - saddleOp L z₂‖ ≤ R * ‖z₁ - z₂‖ :=
  (isSmoothSaddle_iff_lipschitz_saddleOp.1 h).2.2 z₁ z₂

/-- Monotonicity of `IsSmoothSaddle` in the smoothness parameter `R ≤ R'`. -/
theorem IsSmoothSaddle.mono {R R' : ℝ} {L : WithLp 2 (X × Y) → ℝ}
    (h : IsSmoothSaddle R L) (hRR' : R ≤ R') : IsSmoothSaddle R' L :=
  TauCeti.HasLipschitzGrad.mono h hRR'

/-- **Rockafellar's saddle monotonicity theorem**: for any globally differentiable convex-concave
function `L : WithLp 2 (X × Y) → ℝ`, the associated saddle operator `saddleOp L` is monotone. -/
theorem isMonotoneOperator_saddleOp {L : WithLp 2 (X × Y) → ℝ}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) :
    IsMonotoneOperator (saddleOp L) := by
  rw [isMonotoneOperator_iff]
  intro z₁ z₂
  have hz₁ : WithLp.toLp 2 (z₁.fst, z₁.snd) = z₁ := toLp_fst_snd z₁
  have hz₂ : WithLp.toLp 2 (z₂.fst, z₂.snd) = z₂ := toLp_fst_snd z₂
  have hdx₁ := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_fst (hd z₁))
  have hdx₂ := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_fst (hd z₂))
  have hdy₁ : HasFDerivAt (fun y : Y ↦ -L (WithLp.toLp 2 (z₁.fst, y)))
      (innerSL ℝ (-gradient (fun y : Y ↦ L (WithLp.toLp 2 (z₁.fst, y))) z₁.snd)) z₁.snd := by
    refine (hasFDerivAt_innerSL_of_differentiableAt
      (differentiableAt_partial_snd (hd z₁))).neg.congr_fderiv ?_
    ext v
    simp
  have hdy₂ : HasFDerivAt (fun y : Y ↦ -L (WithLp.toLp 2 (z₂.fst, y)))
      (innerSL ℝ (-gradient (fun y : Y ↦ L (WithLp.toLp 2 (z₂.fst, y))) z₂.snd)) z₂.snd := by
    refine (hasFDerivAt_innerSL_of_differentiableAt
      (differentiableAt_partial_snd (hd z₂))).neg.congr_fderiv ?_
    ext v
    simp
  have ineq₁ := (hcc.convexOn_fst z₁.snd).add_inner_le_of_hasFDerivAt
    (g := fun x ↦ gradient (fun x' : X ↦ L (WithLp.toLp 2 (x', z₁.snd))) x) hdx₁ z₂.fst
  have ineq₂ := (hcc.convexOn_fst z₂.snd).add_inner_le_of_hasFDerivAt
    (g := fun x ↦ gradient (fun x' : X ↦ L (WithLp.toLp 2 (x', z₂.snd))) x) hdx₂ z₁.fst
  have ineq₃ := (hcc.convexOn_neg_snd z₁.fst).add_inner_le_of_hasFDerivAt
    (g := fun y ↦ -gradient (fun y' : Y ↦ L (WithLp.toLp 2 (z₁.fst, y'))) y) hdy₁ z₂.snd
  have ineq₄ := (hcc.convexOn_neg_snd z₂.fst).add_inner_le_of_hasFDerivAt
    (g := fun y ↦ -gradient (fun y' : Y ↦ L (WithLp.toLp 2 (z₂.fst, y'))) y) hdy₂ z₁.snd
  rw [WithLp.prod_inner_apply]
  change 0 ≤ ⟪(saddleOp L z₁ - saddleOp L z₂).fst, z₁.fst - z₂.fst⟫ +
    ⟪(saddleOp L z₁ - saddleOp L z₂).snd, z₁.snd - z₂.snd⟫
  rw [WithLp.sub_fst, WithLp.sub_snd, saddleOp_fst, saddleOp_fst, saddleOp_snd, saddleOp_snd]
  have hx_expand :
      ⟪gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z₁.snd))) z₁.fst -
          gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z₂.snd))) z₂.fst, z₁.fst - z₂.fst⟫ =
        -⟪gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z₁.snd))) z₁.fst, z₂.fst - z₁.fst⟫ -
          ⟪gradient (fun x : X ↦ L (WithLp.toLp 2 (x, z₂.snd))) z₂.fst, z₁.fst - z₂.fst⟫ := by
    have hswap : z₁.fst - z₂.fst = -(z₂.fst - z₁.fst) := by abel
    rw [inner_sub_left]
    conv_lhs => enter [1]; rw [hswap, inner_neg_right]
  have hy_expand :
      ⟪-gradient (fun y : Y ↦ L (WithLp.toLp 2 (z₁.fst, y))) z₁.snd -
          -gradient (fun y : Y ↦ L (WithLp.toLp 2 (z₂.fst, y))) z₂.snd, z₁.snd - z₂.snd⟫ =
        -⟪-gradient (fun y : Y ↦ L (WithLp.toLp 2 (z₁.fst, y))) z₁.snd, z₂.snd - z₁.snd⟫ -
          ⟪-gradient (fun y : Y ↦ L (WithLp.toLp 2 (z₂.fst, y))) z₂.snd, z₁.snd - z₂.snd⟫ := by
    have hswap : z₁.snd - z₂.snd = -(z₂.snd - z₁.snd) := by abel
    rw [inner_sub_left]
    conv_lhs => enter [1]; rw [hswap, inner_neg_right]
  rw [hx_expand, hy_expand]
  linarith

/-- Symmetric inner-product form `0 ≤ ⟪saddleOp L z₁ - saddleOp L z₂, z₁ - z₂⟫` of Rockafellar's
monotonicity theorem. -/
theorem inner_saddleOp_sub_nonneg_left {L : WithLp 2 (X × Y) → ℝ}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) (z₁ z₂ : WithLp 2 (X × Y)) :
    0 ≤ ⟪saddleOp L z₁ - saddleOp L z₂, z₁ - z₂⟫ :=
  isMonotoneOperator_saddleOp hd hcc z₁ z₂

/-- Symmetric inner-product form `0 ≤ ⟪z₁ - z₂, saddleOp L z₁ - saddleOp L z₂⟫` of Rockafellar's
monotonicity theorem. -/
theorem inner_saddleOp_sub_nonneg_right {L : WithLp 2 (X × Y) → ℝ}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) (z₁ z₂ : WithLp 2 (X × Y)) :
    0 ≤ ⟪z₁ - z₂, saddleOp L z₁ - saddleOp L z₂⟫ := by
  rw [real_inner_comm]
  exact isMonotoneOperator_saddleOp hd hcc z₁ z₂

/-- First-order necessary condition at a saddle point: if `L` is differentiable at `zStar` and
`IsSaddlePoint L zStar`, then `saddleOp L zStar = 0`. -/
theorem saddleOp_eq_zero_of_isSaddlePoint {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hd : DifferentiableAt ℝ L zStar) (hs : IsSaddlePoint L zStar) :
    saddleOp L zStar = 0 := by
  have hdx := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_fst hd)
  have hdy := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_snd hd)
  have hmin : IsLocalMin (fun x : X ↦ L (WithLp.toLp 2 (x, zStar.snd))) zStar.fst := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa only [toLp_fst_snd] using hs.le_of_fst x
  have hmax : IsLocalMax (fun y : Y ↦ L (WithLp.toLp 2 (zStar.fst, y))) zStar.snd := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simpa only [toLp_fst_snd] using hs.le_of_snd y
  have hgx0 := hmin.hasFDerivAt_eq_zero hdx
  have hgy0 := hmax.hasFDerivAt_eq_zero hdy
  have hx_zero : gradient (fun x : X ↦ L (WithLp.toLp 2 (x, zStar.snd))) zStar.fst = 0 := by
    have hsq := DFunLike.congr_fun hgx0
      (gradient (fun x : X ↦ L (WithLp.toLp 2 (x, zStar.snd))) zStar.fst)
    simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  have hy_zero : gradient (fun y : Y ↦ L (WithLp.toLp 2 (zStar.fst, y))) zStar.snd = 0 := by
    have hsq := DFunLike.congr_fun hgy0
      (gradient (fun y : Y ↦ L (WithLp.toLp 2 (zStar.fst, y))) zStar.snd)
    simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at hsq
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  apply WithLp.ofLp_injective 2
  ext
  · simp [hx_zero]
  · simp [hy_zero]

/-- First-order necessary condition for `gradient L` at a differentiable saddle point. -/
theorem gradient_eq_zero_of_isSaddlePoint {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hd : DifferentiableAt ℝ L zStar) (hs : IsSaddlePoint L zStar) :
    gradient L zStar = 0 := by
  rw [gradient_eq_saddleFlip_saddleOp hd, saddleOp_eq_zero_of_isSaddlePoint hd hs, map_zero]

/-- For a differentiable convex-concave function `L`, vanishing of `saddleOp L zStar` implies that
`zStar` is a global saddle point. -/
theorem isSaddlePoint_of_saddleOp_eq_zero {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) (h0 : saddleOp L zStar = 0) :
    IsSaddlePoint L zStar := by
  have hgx : gradient (fun x : X ↦ L (WithLp.toLp 2 (x, zStar.snd))) zStar.fst = 0 := by
    simpa using congrArg WithLp.fst h0
  have hgy : -gradient (fun y : Y ↦ L (WithLp.toLp 2 (zStar.fst, y))) zStar.snd = 0 := by
    simpa using congrArg WithLp.snd h0
  have hdx := hasFDerivAt_innerSL_of_differentiableAt (differentiableAt_partial_fst (hd zStar))
  have hdy : HasFDerivAt (fun y : Y ↦ -L (WithLp.toLp 2 (zStar.fst, y)))
      (innerSL ℝ (-gradient (fun y : Y ↦ L (WithLp.toLp 2 (zStar.fst, y))) zStar.snd))
      zStar.snd := by
    refine (hasFDerivAt_innerSL_of_differentiableAt
      (differentiableAt_partial_snd (hd zStar))).neg.congr_fderiv ?_
    ext v
    simp
  intro x y
  refine ⟨?_, ?_⟩
  · have hy_ineq := (hcc.convexOn_neg_snd zStar.fst).add_inner_le_of_hasFDerivAt
      (g := fun y' ↦ -gradient (fun y'' : Y ↦ L (WithLp.toLp 2 (zStar.fst, y''))) y') hdy y
    rw [hgy, inner_zero_left, add_zero, toLp_fst_snd] at hy_ineq
    linarith
  · have hx_ineq := (hcc.convexOn_fst zStar.snd).add_inner_le_of_hasFDerivAt
      (g := fun x' ↦ gradient (fun x'' : X ↦ L (WithLp.toLp 2 (x'', zStar.snd))) x') hdx x
    rw [hgx, inner_zero_left, add_zero, toLp_fst_snd] at hx_ineq
    exact hx_ineq

/-- First-order saddle-point characterization for differentiable convex-concave functions:
`IsSaddlePoint L zStar ↔ saddleOp L zStar = 0`. -/
theorem isSaddlePoint_iff_saddleOp_eq_zero {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) :
    IsSaddlePoint L zStar ↔ saddleOp L zStar = 0 :=
  ⟨saddleOp_eq_zero_of_isSaddlePoint (hd zStar), isSaddlePoint_of_saddleOp_eq_zero hd hcc⟩

/-- First-order saddle-point characterization via the joint gradient: for differentiable
convex-concave `L`, `IsSaddlePoint L zStar ↔ gradient L zStar = 0`. -/
theorem isSaddlePoint_iff_gradient_eq_zero {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) :
    IsSaddlePoint L zStar ↔ gradient L zStar = 0 := by
  rw [isSaddlePoint_iff_saddleOp_eq_zero hd hcc, gradient_eq_saddleFlip_saddleOp (hd zStar),
    map_eq_zero_iff _ saddleFlip.injective]

end HilbertSaddle

section ZeroSet

/-- The zero set `Z_*(G) = {z | G z = 0}` of a single-valued operator `G : Z → Z`. -/
def zeroSetOp {Z : Type*} [Zero Z] (G : Z → Z) : Set Z := {z | G z = 0}

/-- Definitional unfolding of `zeroSetOp`. -/
theorem zeroSetOp_def {Z : Type*} [Zero Z] (G : Z → Z) : zeroSetOp G = {z | G z = 0} := rfl

/-- Membership characterization for `zeroSetOp`: `z ∈ zeroSetOp G ↔ G z = 0`. -/
@[simp, grind =]
theorem mem_zeroSetOp_iff {Z : Type*} [Zero Z] {G : Z → Z} {z : Z} : z ∈ zeroSetOp G ↔ G z = 0 :=
  Iff.rfl

/-- Bridge identifying `zeroSetOp G` with `MonotoneOperator.zeroSet (MonotoneOperator.ofFun G)`. -/
theorem zeroSetOp_eq_zeroSet_ofFun {Z : Type*} [Zero Z] (G : Z → Z) :
    zeroSetOp G = MonotoneOperator.zeroSet (MonotoneOperator.ofFun G) :=
  (MonotoneOperator.zeroSet_ofFun G).symm

/-- For a differentiable convex-concave function `L` on a Hilbert product, the zero set of
`saddleOp L` coincides with the set of global saddle points of `L`. -/
theorem mem_zeroSetOp_saddleOp_iff_isSaddlePoint {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)}
    (hd : Differentiable ℝ L) (hcc : IsConvexConcave L) :
    zStar ∈ zeroSetOp (saddleOp L) ↔ IsSaddlePoint L zStar :=
  (isSaddlePoint_iff_saddleOp_eq_zero hd hcc).symm

end ZeroSet

end SaddleOperator

/-! ### Single-valued `ρ`-comonotonicity and bridges to monotone/co-hypomonotone operators -/

section Comonotone

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- A single-valued operator `G : Z → Z` on a real inner product space is `ρ`-comonotone if
`ρ * ‖G z₁ - G z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫` for all `z₁, z₂ : Z`. For `ρ > 0` this is
cocoercivity, for `ρ = 0` monotonicity, and for `ρ < 0` negative comonotonicity. -/
def IsComonotone (ρ : ℝ) (G : Z → Z) : Prop :=
  ∀ z₁ z₂ : Z, ρ * ‖G z₁ - G z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫

/-- Definitional unfolding of `IsComonotone`. -/
theorem isComonotone_def (ρ : ℝ) (G : Z → Z) :
    IsComonotone ρ G = ∀ z₁ z₂ : Z, ρ * ‖G z₁ - G z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫ := rfl

/-- Unfolding characterization of `IsComonotone`. -/
@[simp, grind =]
theorem isComonotone_iff {ρ : ℝ} {G : Z → Z} :
    IsComonotone ρ G ↔ ∀ z₁ z₂ : Z, ρ * ‖G z₁ - G z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫ := Iff.rfl

/-- `0`-comonotonicity coincides with operator monotonicity `IsMonotoneOperator`. -/
theorem isComonotone_zero_iff {G : Z → Z} : IsComonotone 0 G ↔ IsMonotoneOperator G := by
  simp [isComonotone_iff, isMonotoneOperator_iff]

/-- Equivalence between `IsComonotone ρ G` and `IsCocoercive ρ G`. -/
theorem isComonotone_iff_isCocoercive {ρ : ℝ} {G : Z → Z} : IsComonotone ρ G ↔ IsCocoercive ρ G :=
  Iff.rfl

/-- Equivalence between single-valued `ρ`-comonotonicity of `G` and `(-ρ)`-co-hypomonotonicity of
the graph lift `MonotoneOperator.ofFun G`. -/
theorem isComonotone_iff_isSetCohypomonotone {ρ : ℝ} {G : Z → Z} :
    IsComonotone ρ G ↔ MonotoneOperator.IsSetCohypomonotone (-ρ) (MonotoneOperator.ofFun G) :=
  MonotoneOperator.isSetCohypomonotone_neg_ofFun_iff.symm

/-- Antitonicity of `IsComonotone` in the comonotonicity parameter: if `ρ₁ ≤ ρ₂` and `G` is
`ρ₂`-comonotone, then `G` is `ρ₁`-comonotone. -/
theorem IsComonotone.mono {ρ₁ ρ₂ : ℝ} {G : Z → Z} (hρ : ρ₁ ≤ ρ₂) (hG : IsComonotone ρ₂ G) :
    IsComonotone ρ₁ G :=
  fun z₁ z₂ ↦ (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)).trans (hG z₁ z₂)

/-- Every `ρ`-comonotone operator with `0 ≤ ρ` is monotone. -/
theorem IsComonotone.isMonotoneOperator {ρ : ℝ} {G : Z → Z} (hG : IsComonotone ρ G)
    (hρ : 0 ≤ ρ) : IsMonotoneOperator G :=
  isComonotone_zero_iff.1 (hG.mono hρ)

/-- Every monotone operator is `ρ`-comonotone for all `ρ ≤ 0`. -/
theorem IsMonotoneOperator.isComonotone_of_nonpos {ρ : ℝ} {G : Z → Z}
    (hG : IsMonotoneOperator G) (hρ : ρ ≤ 0) : IsComonotone ρ G :=
  (isComonotone_zero_iff.2 hG).mono hρ

/-- Specialization of `ρ`-comonotonicity at an operator zero `G zStar = 0`:
`ρ * ‖G z‖ ^ 2 ≤ ⟪G z, z - zStar⟫`. -/
theorem IsComonotone.mul_norm_sq_le_inner_of_eq_zero {ρ : ℝ} {G : Z → Z}
    (hG : IsComonotone ρ G) {zStar : Z} (hz : G zStar = 0) (z : Z) :
    ρ * ‖G z‖ ^ 2 ≤ ⟪G z, z - zStar⟫ := by
  simpa only [hz, sub_zero] using hG z zStar

/-- Specialization of `ρ`-comonotonicity at `zStar ∈ zeroSetOp G`. -/
theorem IsComonotone.mul_norm_sq_le_inner_of_mem_zeroSetOp {ρ : ℝ} {G : Z → Z}
    (hG : IsComonotone ρ G) {zStar : Z} (hz : zStar ∈ zeroSetOp G) (z : Z) :
    ρ * ‖G z‖ ^ 2 ≤ ⟪G z, z - zStar⟫ :=
  hG.mul_norm_sq_le_inner_of_eq_zero hz z

end Comonotone

/-! ### `(1 + δ)` squared-norm inequality and moving-anchor weight sequences -/

section MovingAnchorWeights

/-- **Parameterized `(1 + δ)` squared-norm triangle inequality**: for all `u, v, w` in a real
inner product space and `0 < δ`,
`‖u - w‖ ^ 2 ≤ (1 + δ) * ‖u - v‖ ^ 2 + (1 + 1 / δ) * ‖v - w‖ ^ 2`. -/
theorem norm_sub_sq_le_one_add_mul {Z : Type*} [SeminormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (u v w : Z) {δ : ℝ} (hδ : 0 < δ) :
    ‖u - w‖ ^ 2 ≤ (1 + δ) * ‖u - v‖ ^ 2 + (1 + 1 / δ) * ‖v - w‖ ^ 2 := by
  have hsplit : u - w = (u - v) + (v - w) := by abel
  rw [hsplit, norm_add_sq_real]
  have hcs : ⟪u - v, v - w⟫ ≤ ‖u - v‖ * ‖v - w‖ := real_inner_le_norm (u - v) (v - w)
  have hyoung : 2 * (‖u - v‖ * ‖v - w‖) ≤ δ * ‖u - v‖ ^ 2 + (1 / δ) * ‖v - w‖ ^ 2 := by
    have hmul : δ * (2 * (‖u - v‖ * ‖v - w‖)) ≤
        δ * (δ * ‖u - v‖ ^ 2 + (1 / δ) * ‖v - w‖ ^ 2) := by
      have hcancel : δ * (1 / δ) = 1 := mul_one_div_cancel hδ.ne'
      have hexp : δ * (δ * ‖u - v‖ ^ 2 + (1 / δ) * ‖v - w‖ ^ 2) -
          δ * (2 * (‖u - v‖ * ‖v - w‖)) =
          (δ * ‖u - v‖ - ‖v - w‖) ^ 2 + (δ * (1 / δ) - 1) * ‖v - w‖ ^ 2 := by ring
      have hnn : 0 ≤ (δ * ‖u - v‖ - ‖v - w‖) ^ 2 := sq_nonneg _
      rw [hcancel, sub_self, zero_mul, add_zero] at hexp
      linarith
    exact le_of_mul_le_mul_left hmul hδ
  linarith

/-- Moving-anchor Lyapunov weight sequence `c_k`, defined recursively by `c_0 = c₀` and
`c_{k+1} = c_k / (1 + δ_k)`. -/
def cSeq (c₀ : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => cSeq c₀ δ k / (1 + δ k)

/-- Stepwise definitional equation for `cSeq`. -/
theorem cSeq_def (c₀ : ℝ) (δ : ℕ → ℝ) :
    ∀ k : ℕ, cSeq c₀ δ k = match k with | 0 => c₀ | m + 1 => cSeq c₀ δ m / (1 + δ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `cSeq c₀ δ 0 = c₀`. -/
@[simp, grind =]
theorem cSeq_zero (c₀ : ℝ) (δ : ℕ → ℝ) : cSeq c₀ δ 0 = c₀ := rfl

/-- Recursive step `cSeq c₀ δ (k + 1) = cSeq c₀ δ k / (1 + δ k)`. -/
@[simp, grind =]
theorem cSeq_succ (c₀ : ℝ) (δ : ℕ → ℝ) (k : ℕ) : cSeq c₀ δ (k + 1) = cSeq c₀ δ k / (1 + δ k) := rfl

/-- Closed-form finite-product formula `cSeq c₀ δ k = c₀ * ∏ i ∈ Finset.range k, (1 + δ i)⁻¹`. -/
theorem cSeq_eq_mul_prod (c₀ : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    cSeq c₀ δ k = c₀ * ∏ i ∈ Finset.range k, (1 + δ i)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [cSeq_succ, ih, Finset.prod_range_succ, div_eq_mul_inv, mul_assoc]

/-- Exponential-logarithmic representation of `cSeq` when `∀ i, 0 ≤ δ i`:
`cSeq c₀ δ k = c₀ * Real.exp (-∑ i ∈ Finset.range k, Real.log (1 + δ i))`. -/
theorem cSeq_eq_mul_exp_neg_sum (c₀ : ℝ) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (k : ℕ) :
    cSeq c₀ δ k = c₀ * Real.exp (-∑ i ∈ Finset.range k, Real.log (1 + δ i)) := by
  rw [cSeq_eq_mul_prod]
  congr 1
  have hterm : ∀ i ∈ Finset.range k, (1 + δ i)⁻¹ = Real.exp (-Real.log (1 + δ i)) := fun i _ ↦ by
    rw [Real.exp_neg, Real.exp_log (by linarith [hδ i])]
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Nonnegativity of `cSeq c₀ δ k` when `0 ≤ c₀` and `∀ i, 0 ≤ δ i`. -/
theorem cSeq_nonneg {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ i, 0 ≤ δ i) (k : ℕ) :
    0 ≤ cSeq c₀ δ k := by
  rw [cSeq_eq_mul_exp_neg_sum c₀ hδ k]
  exact mul_nonneg hc₀ (Real.exp_pos _).le

/-- Strict positivity of `cSeq c₀ δ k` when `0 < c₀` and `∀ i, 0 ≤ δ i`. -/
theorem cSeq_pos {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i) (k : ℕ) :
    0 < cSeq c₀ δ k := by
  rw [cSeq_eq_mul_exp_neg_sum c₀ hδ k]
  exact mul_pos hc₀ (Real.exp_pos _)

/-- Exact step cancellation `cSeq c₀ δ (k + 1) * (1 + δ k) = cSeq c₀ δ k` when `0 ≤ δ k`. -/
theorem cSeq_succ_mul_one_add (c₀ : ℝ) {δ : ℕ → ℝ} {k : ℕ} (hδ : 0 ≤ δ k) :
    cSeq c₀ δ (k + 1) * (1 + δ k) = cSeq c₀ δ k :=
  div_mul_cancel₀ (cSeq c₀ δ k) (by linarith)

/-- `cSeq c₀ δ` is antitone (nonincreasing) whenever `0 ≤ c₀` and `∀ i, 0 ≤ δ i`. -/
theorem antitone_cSeq {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ i, 0 ≤ δ i) :
    Antitone (cSeq c₀ δ) :=
  antitone_nat_of_succ_le fun k ↦ div_le_self (cSeq_nonneg hc₀ hδ k) (by linarith [hδ k])

/-- Strict one-step decrease `cSeq c₀ δ (k + 1) < cSeq c₀ δ k` when `0 < c₀`, `∀ i, 0 ≤ δ i`, and
`0 < δ k`. -/
theorem cSeq_succ_lt {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i) {k : ℕ}
    (hδk : 0 < δ k) : cSeq c₀ δ (k + 1) < cSeq c₀ δ k :=
  div_lt_self (cSeq_pos hc₀ hδ k) (by linarith)

/-- Moving-anchor step-size schedule `γ_k`, with `γ_0 = 0` and
`γ_{k+1} = B_{k+1} / (c_{k+1} * (1 + 1 / δ_k))`. -/
def anchorGamma (B c δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => B (k + 1) / (c (k + 1) * (1 + 1 / δ k))

/-- Stepwise definitional equation for `anchorGamma`. -/
theorem anchorGamma_def (B c δ : ℕ → ℝ) :
    ∀ k : ℕ, anchorGamma B c δ k =
      match k with | 0 => 0 | m + 1 => B (m + 1) / (c (m + 1) * (1 + 1 / δ m))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `anchorGamma B c δ 0 = 0`. -/
@[simp, grind =]
theorem anchorGamma_zero (B c δ : ℕ → ℝ) : anchorGamma B c δ 0 = 0 := rfl

/-- Recursive value `anchorGamma B c δ (k + 1) = B (k + 1) / (c (k + 1) * (1 + 1 / δ k))`. -/
@[simp, grind =]
theorem anchorGamma_succ (B c δ : ℕ → ℝ) (k : ℕ) :
    anchorGamma B c δ (k + 1) = B (k + 1) / (c (k + 1) * (1 + 1 / δ k)) := rfl

/-- Nonnegativity of `anchorGamma B c δ (k + 1)` when `0 ≤ B (k + 1)`, `0 ≤ c (k + 1)`, and
`0 < δ k`. -/
theorem anchorGamma_succ_nonneg {B c δ : ℕ → ℝ} {k : ℕ} (hB : 0 ≤ B (k + 1))
    (hc : 0 ≤ c (k + 1)) (hδ : 0 < δ k) : 0 ≤ anchorGamma B c δ (k + 1) :=
  div_nonneg hB (mul_nonneg hc (by positivity))

/-- Strict positivity of `anchorGamma B c δ (k + 1)` when `0 < B (k + 1)`, `0 < c (k + 1)`, and
`0 < δ k`. -/
theorem anchorGamma_succ_pos {B c δ : ℕ → ℝ} {k : ℕ} (hB : 0 < B (k + 1))
    (hc : 0 < c (k + 1)) (hδ : 0 < δ k) : 0 < anchorGamma B c δ (k + 1) :=
  div_pos hB (mul_pos hc (by positivity))

/-- Division-free algebraic cancellation
`c (k + 1) * (1 + 1 / δ k) * anchorGamma B c δ (k + 1) = B (k + 1)` when `c (k + 1) ≠ 0` and
`0 < δ k`. -/
theorem mul_anchorGamma_succ {B c δ : ℕ → ℝ} {k : ℕ} (hc : c (k + 1) ≠ 0) (hδ : 0 < δ k) :
    c (k + 1) * (1 + 1 / δ k) * anchorGamma B c δ (k + 1) = B (k + 1) := by
  rw [anchorGamma_succ]
  have hpos : 0 < 1 + 1 / δ k := by positivity
  exact mul_div_cancel₀ (B (k + 1)) (mul_ne_zero hc hpos.ne')

/-- Ratio identity `B (k + 1) / anchorGamma B c δ (k + 1) = c (k + 1) * (1 + 1 / δ k)` when
`B (k + 1) ≠ 0`. -/
theorem div_anchorGamma_succ {B c δ : ℕ → ℝ} {k : ℕ} (hB : B (k + 1) ≠ 0) :
    B (k + 1) / anchorGamma B c δ (k + 1) = c (k + 1) * (1 + 1 / δ k) := by
  rw [anchorGamma_succ, div_div_cancel₀ hB]

/-- Core one-step moving-anchor quadratic cancellation: for any `zStar, zBar, zBarNext` in a real
inner product space, `0 ≤ c₀`, `∀ i, 0 ≤ δ i`, and `0 < δ k`,
`0 ≤ c_k ‖zStar - zBar‖² - c_{k+1} ‖zStar - zBarNext‖² + c_{k+1} (1 + 1 / δ_k) ‖zBar - zBarNext‖²`.
-/
theorem anchor_step_dissipation_nonneg {Z : Type*} [SeminormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ i, 0 ≤ δ i)
    {k : ℕ} (hδk : 0 < δ k) (zStar zBar zBarNext : Z) :
    0 ≤ cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2 - cSeq c₀ δ (k + 1) * ‖zStar - zBarNext‖ ^ 2 +
      cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * ‖zBar - zBarNext‖ ^ 2 := by
  have hc_nn : 0 ≤ cSeq c₀ δ (k + 1) := cSeq_nonneg hc₀ hδ (k + 1)
  have hcs := mul_le_mul_of_nonneg_left
    (norm_sub_sq_le_one_add_mul zStar zBar zBarNext hδk) hc_nn
  rw [mul_add, ← mul_assoc, ← mul_assoc, cSeq_succ_mul_one_add c₀ (hδ k)] at hcs
  linarith

/-- One-step moving-anchor Lyapunov cancellation along the explicit anchor update
`zBarNext = zBar + anchorGamma B (cSeq c₀ δ) δ (k + 1) • g`: whenever `0 < c₀`, `∀ i, 0 ≤ δ i`,
and `0 < δ k`,
`0 ≤ B (k + 1) * ⟪g, zBarNext - zBar⟫ + c_k ‖zStar - zBar‖² - c_{k+1} ‖zStar - zBarNext‖²`. -/
theorem anchor_update_lyapunov_nonneg {Z : Type*} [SeminormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {c₀ : ℝ} {B δ : ℕ → ℝ} (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i)
    {k : ℕ} (hδk : 0 < δ k) (zStar zBar g : Z) :
    let γ := anchorGamma B (cSeq c₀ δ) δ (k + 1)
    0 ≤ B (k + 1) * ⟪g, (zBar + γ • g) - zBar⟫ +
      cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2 -
      cSeq c₀ δ (k + 1) * ‖zStar - (zBar + γ • g)‖ ^ 2 := by
  intro γ
  have hdiss := anchor_step_dissipation_nonneg hc₀.le hδ hδk zStar zBar (zBar + γ • g)
  have hc_ne : cSeq c₀ δ (k + 1) ≠ 0 := (cSeq_pos hc₀ hδ (k + 1)).ne'
  have hγ_cancel : cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * γ = B (k + 1) :=
    mul_anchorGamma_succ hc_ne hδk
  have hin : B (k + 1) * ⟪g, (zBar + γ • g) - zBar⟫ =
      cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * ‖zBar - (zBar + γ • g)‖ ^ 2 := by
    have hdiff1 : (zBar + γ • g) - zBar = γ • g := add_sub_cancel_left zBar (γ • g)
    have hdiff2 : zBar - (zBar + γ • g) = -(γ • g) := by abel
    rw [hdiff1, hdiff2, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, ← hγ_cancel]
    ring
  linarith

/-- Asymptotic moving-anchor weight
`c_∞ = c₀ * exp(-∑' k : ℕ, log(1 + δ_k))`. -/
def cInf (c₀ : ℝ) (δ : ℕ → ℝ) : ℝ :=
  c₀ * Real.exp (-∑' k : ℕ, Real.log (1 + δ k))

/-- Definitional unfolding of `cInf`. -/
theorem cInf_def (c₀ : ℝ) (δ : ℕ → ℝ) :
    cInf c₀ δ = c₀ * Real.exp (-∑' k : ℕ, Real.log (1 + δ k)) :=
  rfl

/-- `cInf 0 δ = 0`. -/
@[simp, grind =]
theorem cInf_zero_left (δ : ℕ → ℝ) :
    cInf 0 δ = 0 := by
  simp [cInf]

/-- Nonnegativity of `cInf c₀ δ` when `0 ≤ c₀`. -/
theorem cInf_nonneg {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (δ : ℕ → ℝ) :
    0 ≤ cInf c₀ δ :=
  mul_nonneg hc₀ (Real.exp_pos _).le

/-- Strict positivity of `cInf c₀ δ` whenever `0 < c₀`. -/
theorem cInf_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (δ : ℕ → ℝ) :
    0 < cInf c₀ δ :=
  mul_pos hc₀ (Real.exp_pos _)

/-- Convergence of the moving-anchor weight sequence `cSeq c₀ δ` to `cInf c₀ δ` whenever
`∀ k, 0 ≤ δ k` and `Summable (fun k ↦ Real.log (1 + δ k))`. -/
theorem tendsto_cSeq_cInf (c₀ : ℝ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k))) :
    Tendsto (cSeq c₀ δ) atTop (𝓝 (cInf c₀ δ)) := by
  have heq : cSeq c₀ δ = fun k ↦ c₀ * Real.exp (-∑ i ∈ Finset.range k, Real.log (1 + δ i)) :=
    funext (cSeq_eq_mul_exp_neg_sum c₀ hδ)
  rw [heq, cInf_def]
  have hlim : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, Real.log (1 + δ i)) atTop
      (𝓝 (∑' k : ℕ, Real.log (1 + δ k))) :=
    hsum.hasSum.tendsto_sum_nat
  exact (Real.continuous_exp.tendsto _).comp hlim.neg |>.const_mul c₀

/-- Uniform lower bound `cInf c₀ δ ≤ cSeq c₀ δ k` for all `k : ℕ` whenever `0 ≤ c₀`,
`∀ k, 0 ≤ δ k`, and `Summable (fun k ↦ Real.log (1 + δ k))`. -/
theorem cInf_le_cSeq {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ k, 0 ≤ δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k))) (k : ℕ) :
    cInf c₀ δ ≤ cSeq c₀ δ k := by
  rw [cInf_def, cSeq_eq_mul_exp_neg_sum c₀ hδ k]
  have hlog_nn : ∀ i : ℕ, 0 ≤ Real.log (1 + δ i) := fun i ↦ Real.log_nonneg (by linarith [hδ i])
  have hle : ∑ i ∈ Finset.range k, Real.log (1 + δ i) ≤ ∑' i : ℕ, Real.log (1 + δ i) :=
    hsum.sum_le_tsum (Finset.range k) (fun i _ ↦ hlog_nn i)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hle)) hc₀

/-- Any nonnegative summable sequence `δ : ℕ → ℝ` satisfies
`Summable (fun k ↦ Real.log (1 + δ k))`. -/
theorem summable_log_one_add_of_summable {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hsum : Summable δ) :
    Summable (fun k ↦ Real.log (1 + δ k)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ Real.log_nonneg (by linarith [hδ k])) (fun k ↦ ?_) hsum
  have hpos : 0 < 1 + δ k := by linarith [hδ k]
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Canonical geometric moving-anchor schedule `geomDelta d k = d * (1 / 2) ^ k`. -/
def geomDelta (d : ℝ) (k : ℕ) : ℝ :=
  d * (1 / 2 : ℝ) ^ k

/-- Definitional unfolding of `geomDelta`. -/
theorem geomDelta_def (d : ℝ) :
    geomDelta d = fun k : ℕ ↦ d * (1 / 2 : ℝ) ^ k :=
  rfl

/-- Pointwise evaluation formula for `geomDelta`. -/
@[simp, grind =]
theorem geomDelta_apply (d : ℝ) (k : ℕ) :
    geomDelta d k = d * (1 / 2 : ℝ) ^ k :=
  rfl

/-- Nonnegativity of `geomDelta d k` for `0 ≤ d`. -/
theorem geomDelta_nonneg {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    0 ≤ geomDelta d k :=
  mul_nonneg hd (by positivity)

/-- Strict positivity of `geomDelta d k` for `0 < d`. -/
theorem geomDelta_pos {d : ℝ} (hd : 0 < d) (k : ℕ) :
    0 < geomDelta d k :=
  mul_pos hd (by positivity)

/-- Summability of the geometric schedule `geomDelta d`. -/
theorem summable_geomDelta (d : ℝ) :
    Summable (geomDelta d) :=
  summable_geometric_two.mul_left d

/-- Summability of `k ↦ Real.log (1 + geomDelta d k)` for `0 ≤ d`. -/
theorem summable_log_one_add_geomDelta {d : ℝ} (hd : 0 ≤ d) :
    Summable (fun k ↦ Real.log (1 + geomDelta d k)) :=
  summable_log_one_add_of_summable (geomDelta_nonneg hd) (summable_geomDelta d)

/-- Existence of a strictly positive initial anchor weight `c₀ > 0` achieving any prescribed lower
bound `C ≤ cInf c₀ δ`. -/
theorem exists_c0_pos_and_le_cInf (δ : ℕ → ℝ) (C : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ C ≤ cInf c₀ δ := by
  let c₀ := max 1 C * Real.exp (∑' k : ℕ, Real.log (1 + δ k))
  have hc₀_pos : 0 < c₀ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)) (Real.exp_pos _)
  refine ⟨c₀, hc₀_pos, ?_⟩
  rw [cInf_def]
  have hcancel : c₀ * Real.exp (-∑' k : ℕ, Real.log (1 + δ k)) = max 1 C := by
    dsimp only [c₀]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcancel]
  exact le_max_right 1 C

end MovingAnchorWeights

/-! ### Concrete planar benchmark saddle functions -/

section BenchmarkSaddleFunctions

/-- Shared calculus helper for planar quadratic saddle objectives of the form
`(a / 2) * x ^ 2 + b * x * y - (a / 2) * y ^ 2` on `WithLp 2 (ℝ × ℝ)`. -/
private lemma hasFDerivAt_planarQuad (a b : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt
      (fun w : WithLp 2 (ℝ × ℝ) ↦
        a / 2 * w.fst ^ 2 + b * w.fst * w.snd - a / 2 * w.snd ^ 2)
      (innerSL ℝ (WithLp.toLp 2 (a * z.fst + b * z.snd, b * z.fst - a * z.snd))) z := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  let M := |a| + |b|
  refine ⟨c / (M + 1), div_pos hc (by positivity), fun w hw ↦ ?_⟩
  have hid : (a / 2 * w.fst ^ 2 + b * w.fst * w.snd - a / 2 * w.snd ^ 2) -
      (a / 2 * z.fst ^ 2 + b * z.fst * z.snd - a / 2 * z.snd ^ 2) -
      (innerSL ℝ (WithLp.toLp 2 (a * z.fst + b * z.snd, b * z.fst - a * z.snd))) (w - z) =
      a / 2 * ((w - z).fst ^ 2 - (w - z).snd ^ 2) + b * (w - z).fst * (w - z).snd := by
    simp only [innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.sub_fst, WithLp.sub_snd, RCLike.inner_apply, conj_trivial]
    ring
  rw [hid]
  have hnorm_sq : (w - z).fst ^ 2 + (w - z).snd ^ 2 = ‖w - z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have habs1 : |(w - z).fst ^ 2 - (w - z).snd ^ 2| ≤ ‖w - z‖ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w - z).fst, sq_nonneg (w - z).snd, hnorm_sq]
  have habs2 : 2 * |(w - z).fst * (w - z).snd| ≤ ‖w - z‖ ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|(w - z).fst| - |(w - z).snd|), sq_abs (w - z).fst, sq_abs (w - z).snd,
      hnorm_sq]
  have hquad : ‖a / 2 * ((w - z).fst ^ 2 - (w - z).snd ^ 2) + b * (w - z).fst * (w - z).snd‖ ≤
      M * ‖w - z‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    calc |a / 2 * ((w - z).fst ^ 2 - (w - z).snd ^ 2) + b * (w - z).fst * (w - z).snd|
        ≤ |a / 2 * ((w - z).fst ^ 2 - (w - z).snd ^ 2)| +
            |b * ((w - z).fst * (w - z).snd)| := by
          simpa only [mul_assoc] using abs_add_le _ _
      _ = |a| / 2 * |(w - z).fst ^ 2 - (w - z).snd ^ 2| +
            |b| * |(w - z).fst * (w - z).snd| := by
          rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul]
      _ ≤ |a| / 2 * ‖w - z‖ ^ 2 + |b| * (‖w - z‖ ^ 2 / 2) := by
          nlinarith [abs_nonneg a, abs_nonneg b, habs1, habs2]
      _ ≤ (|a| + |b|) * ‖w - z‖ ^ 2 := by
          nlinarith [abs_nonneg a, abs_nonneg b, sq_nonneg ‖w - z‖]
  have hdist : ‖w - z‖ < c / (M + 1) := by simpa only [dist_eq_norm] using hw
  have hM_mul : M * ‖w - z‖ ≤ c := by
    have h1 : (M + 1) * ‖w - z‖ ≤ c := by
      have hlt := mul_lt_mul_of_pos_left hdist (by positivity : 0 < M + 1)
      rw [mul_div_cancel₀ c (by positivity : M + 1 ≠ 0)] at hlt
      exact hlt.le
    nlinarith [norm_nonneg (w - z)]
  calc ‖a / 2 * ((w - z).fst ^ 2 - (w - z).snd ^ 2) + b * (w - z).fst * (w - z).snd‖
      ≤ M * ‖w - z‖ ^ 2 := hquad
    _ = (M * ‖w - z‖) * ‖w - z‖ := by ring
    _ ≤ c * ‖w - z‖ := mul_le_mul_of_nonneg_right hM_mul (norm_nonneg _)

private lemma convexOn_univ_sq_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  linarith [hid, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- The planar "almost bilinear" benchmark saddle function
`almostBilinear ε (x, y) = ε * x ^ 2 / 2 + x * y - ε * y ^ 2 / 2` on `WithLp 2 (ℝ × ℝ)`. -/
def almostBilinear (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  ε * z.fst ^ 2 / 2 + z.fst * z.snd - ε * z.snd ^ 2 / 2

/-- Definitional unfolding of `almostBilinear`. -/
theorem almostBilinear_def (ε : ℝ) :
    almostBilinear ε =
      fun z : WithLp 2 (ℝ × ℝ) ↦ ε * z.fst ^ 2 / 2 + z.fst * z.snd - ε * z.snd ^ 2 / 2 :=
  rfl

/-- Pointwise evaluation formula for `almostBilinear`. -/
@[simp, grind =]
theorem almostBilinear_apply (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    almostBilinear ε z = ε * z.fst ^ 2 / 2 + z.fst * z.snd - ε * z.snd ^ 2 / 2 :=
  rfl

/-- Exact Fréchet derivative of `almostBilinear ε` on `WithLp 2 (ℝ × ℝ)`. -/
theorem hasFDerivAt_almostBilinear (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (almostBilinear ε)
      (innerSL ℝ (WithLp.toLp 2 (ε * z.fst + z.snd, z.fst - ε * z.snd))) z := by
  have heq : almostBilinear ε =
      fun w : WithLp 2 (ℝ × ℝ) ↦
        ε / 2 * w.fst ^ 2 + 1 * w.fst * w.snd - ε / 2 * w.snd ^ 2 := by
    ext w
    simp only [almostBilinear_apply]
    ring
  rw [heq]
  simpa only [one_mul] using hasFDerivAt_planarQuad ε 1 z

/-- Closed-form joint gradient of `almostBilinear ε`. -/
theorem gradient_almostBilinear (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    gradient (almostBilinear ε) z = WithLp.toLp 2 (ε * z.fst + z.snd, z.fst - ε * z.snd) :=
  gradient_eq_of_hasFDerivAt_innerSL (hasFDerivAt_almostBilinear ε z)

/-- Closed-form saddle operator of `almostBilinear ε`:
`saddleOp (almostBilinear ε) z = (ε * z.fst + z.snd, -z.fst + ε * z.snd)`. -/
theorem saddleOp_almostBilinear (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    saddleOp (almostBilinear ε) z = WithLp.toLp 2 (ε * z.fst + z.snd, -z.fst + ε * z.snd) := by
  rw [saddleOp_eq_of_hasFDerivAt (hasFDerivAt_almostBilinear ε z), saddleFlip_apply]
  apply WithLp.ofLp_injective 2
  ext
  · simp
  · simp only [WithLp.toLp_snd]
    ring

/-- Exact norm scaling `‖saddleOp (almostBilinear ε) z‖ = √(1 + ε ^ 2) * ‖z‖`. -/
theorem norm_saddleOp_almostBilinear (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    ‖saddleOp (almostBilinear ε) z‖ = Real.sqrt (1 + ε ^ 2) * ‖z‖ := by
  have hsq : ‖saddleOp (almostBilinear ε) z‖ ^ 2 = (Real.sqrt (1 + ε ^ 2) * ‖z‖) ^ 2 := by
    rw [saddleOp_almostBilinear, WithLp.prod_norm_sq_eq_of_L2, mul_pow,
      Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq

/-- For `0 ≤ ε`, `almostBilinear ε` is convex-concave on `WithLp 2 (ℝ × ℝ)`. -/
theorem isConvexConcave_almostBilinear {ε : ℝ} (hε : 0 ≤ ε) :
    IsConvexConcave (almostBilinear ε) := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have hquad : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (ε / 2) * x ^ 2) :=
      convexOn_univ_sq_real.smul (div_nonneg hε zero_le_two)
    have haff : ConvexOn ℝ Set.univ (fun x : ℝ ↦ y * x - ε * y ^ 2 / 2) := by
      let l : ℝ →ₗ[ℝ] ℝ := LinearMap.mulRight ℝ y
      have hl : ConvexOn ℝ Set.univ (fun x : ℝ ↦ l x + (-ε * y ^ 2 / 2)) :=
        (l.convexOn convex_univ).add_const _
      refine hl.congr fun x _ ↦ ?_
      simp only [l, LinearMap.mulRight_apply]
      ring
    refine (hquad.add haff).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, almostBilinear_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    ring
  · rw [← neg_convexOn_iff]
    have hquad : ConvexOn ℝ Set.univ (fun y : ℝ ↦ (ε / 2) * y ^ 2) :=
      convexOn_univ_sq_real.smul (div_nonneg hε zero_le_two)
    have haff : ConvexOn ℝ Set.univ (fun y : ℝ ↦ (-x) * y - ε * x ^ 2 / 2) := by
      let l : ℝ →ₗ[ℝ] ℝ := LinearMap.mulRight ℝ (-x)
      have hl : ConvexOn ℝ Set.univ (fun y : ℝ ↦ l y + (-ε * x ^ 2 / 2)) :=
        (l.convexOn convex_univ).add_const _
      refine hl.congr fun y _ ↦ ?_
      simp only [l, LinearMap.mulRight_apply]
      ring
    refine (hquad.add haff).congr fun y _ ↦ ?_
    simp only [Pi.add_apply, Pi.neg_apply, almostBilinear_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    ring

/-- `almostBilinear ε` is `√(1 + ε ^ 2)`-smooth for every `ε : ℝ`. -/
theorem isSmoothSaddle_almostBilinear (ε : ℝ) :
    IsSmoothSaddle (Real.sqrt (1 + ε ^ 2)) (almostBilinear ε) := by
  refine isSmoothSaddle_of_hasLipschitzGrad
    ⟨Real.sqrt_nonneg _, hasFDerivAt_almostBilinear ε, fun z₁ z₂ ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 (ε * z₁.fst + z₁.snd, z₁.fst - ε * z₁.snd) -
      WithLp.toLp 2 (ε * z₂.fst + z₂.snd, z₂.fst - ε * z₂.snd)‖ ^ 2 ≤
      (Real.sqrt (1 + ε ^ 2) * ‖z₁ - z₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity),
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- `saddleOp (almostBilinear ε)` vanishes at the origin `0`. -/
@[simp, grind =]
theorem saddleOp_almostBilinear_zero (ε : ℝ) :
    saddleOp (almostBilinear ε) 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [saddleOp_almostBilinear]

/-- Unique zero of `saddleOp (almostBilinear ε)`: for all `ε : ℝ`,
`saddleOp (almostBilinear ε) z = 0 ↔ z = 0`. -/
theorem saddleOp_almostBilinear_eq_zero_iff (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    saddleOp (almostBilinear ε) z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have hn := congrArg norm h0
    rw [norm_saddleOp_almostBilinear, norm_zero, mul_eq_zero] at hn
    have hsqrt_ne : Real.sqrt (1 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    exact norm_eq_zero.1 (hn.resolve_left hsqrt_ne)
  · rintro rfl
    exact saddleOp_almostBilinear_zero ε

/-- For `0 ≤ ε`, the origin `0` is a global saddle point of `almostBilinear ε`. -/
theorem isSaddlePoint_almostBilinear_zero {ε : ℝ} (hε : 0 ≤ ε) :
    IsSaddlePoint (almostBilinear ε) 0 :=
  isSaddlePoint_of_saddleOp_eq_zero (isSmoothSaddle_almostBilinear ε).differentiable
    (isConvexConcave_almostBilinear hε) (saddleOp_almostBilinear_zero ε)

/-- For `0 ≤ ε`, `0` is the unique global saddle point of `almostBilinear ε`. -/
theorem isSaddlePoint_almostBilinear_iff {ε : ℝ} (hε : 0 ≤ ε) (z : WithLp 2 (ℝ × ℝ)) :
    IsSaddlePoint (almostBilinear ε) z ↔ z = 0 := by
  rw [isSaddlePoint_iff_saddleOp_eq_zero (isSmoothSaddle_almostBilinear ε).differentiable
    (isConvexConcave_almostBilinear hε), saddleOp_almostBilinear_eq_zero_iff]

/-- Pure bilinear specialization (`ε = 0`): `almostBilinear 0` is `1`-smooth. -/
theorem isSmoothSaddle_almostBilinear_zero :
    IsSmoothSaddle 1 (almostBilinear 0) := by
  simpa using isSmoothSaddle_almostBilinear 0

/-- Pure bilinear specialization (`ε = 0`): `saddleOp (almostBilinear 0)` is `0`-comonotone. -/
theorem isComonotone_zero_saddleOp_almostBilinear_zero :
    IsComonotone 0 (saddleOp (almostBilinear 0)) :=
  isComonotone_zero_iff.2
    (isMonotoneOperator_saddleOp isSmoothSaddle_almostBilinear_zero.differentiable
      (isConvexConcave_almostBilinear le_rfl))

/-- Pure bilinear specialization (`ε = 0`): `0` is the unique global saddle point of
`almostBilinear 0`. -/
theorem isSaddlePoint_almostBilinear_zero_iff (z : WithLp 2 (ℝ × ℝ)) :
    IsSaddlePoint (almostBilinear 0) z ↔ z = 0 :=
  isSaddlePoint_almostBilinear_iff le_rfl z

/-- The planar nonconvex-nonconcave `ρ`-comonotone `R`-smooth benchmark quadratic
`negComonotoneQuad ρ R (x, y) = (ρ R^2 / 2) x^2 + R √(1 - ρ^2 R^2) x y - (ρ R^2 / 2) y^2`
on `WithLp 2 (ℝ × ℝ)`. -/
def negComonotoneQuad (ρ R : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  ρ * R ^ 2 / 2 * z.fst ^ 2 + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst * z.snd -
    ρ * R ^ 2 / 2 * z.snd ^ 2

/-- Definitional unfolding of `negComonotoneQuad`. -/
theorem negComonotoneQuad_def (ρ R : ℝ) :
    negComonotoneQuad ρ R =
      fun z : WithLp 2 (ℝ × ℝ) ↦
        ρ * R ^ 2 / 2 * z.fst ^ 2 + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst * z.snd -
          ρ * R ^ 2 / 2 * z.snd ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `negComonotoneQuad`. -/
@[simp, grind =]
theorem negComonotoneQuad_apply (ρ R : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    negComonotoneQuad ρ R z =
      ρ * R ^ 2 / 2 * z.fst ^ 2 + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst * z.snd -
        ρ * R ^ 2 / 2 * z.snd ^ 2 :=
  rfl

/-- Exact Fréchet derivative of `negComonotoneQuad ρ R`. -/
theorem hasFDerivAt_negComonotoneQuad (ρ R : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (negComonotoneQuad ρ R)
      (innerSL ℝ
        (WithLp.toLp 2
          (ρ * R ^ 2 * z.fst + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.snd,
            R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst - ρ * R ^ 2 * z.snd))) z :=
  hasFDerivAt_planarQuad (ρ * R ^ 2) (R * Real.sqrt (1 - ρ ^ 2 * R ^ 2)) z

/-- Closed-form joint gradient of `negComonotoneQuad ρ R`. -/
theorem gradient_negComonotoneQuad (ρ R : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    gradient (negComonotoneQuad ρ R) z =
      WithLp.toLp 2
        (ρ * R ^ 2 * z.fst + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.snd,
          R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst - ρ * R ^ 2 * z.snd) :=
  gradient_eq_of_hasFDerivAt_innerSL (hasFDerivAt_negComonotoneQuad ρ R z)

/-- Closed-form saddle operator of `negComonotoneQuad ρ R`. -/
theorem saddleOp_negComonotoneQuad (ρ R : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    saddleOp (negComonotoneQuad ρ R) z =
      WithLp.toLp 2
        (ρ * R ^ 2 * z.fst + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.snd,
          -R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst + ρ * R ^ 2 * z.snd) := by
  rw [saddleOp_eq_of_hasFDerivAt (hasFDerivAt_negComonotoneQuad ρ R z), saddleFlip_apply]
  apply WithLp.ofLp_injective 2
  ext
  · simp
  · simp only [WithLp.toLp_snd]
    ring

private lemma saddleOp_negComonotoneQuad_sub_eq (ρ R : ℝ) (z₁ z₂ : WithLp 2 (ℝ × ℝ)) :
    saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂ =
      saddleOp (negComonotoneQuad ρ R) (z₁ - z₂) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [saddleOp_negComonotoneQuad] <;> ring

private lemma one_sub_sq_nonneg_of_abs_mul_le_one {ρ R : ℝ} (hρR : |ρ * R| ≤ 1) :
    0 ≤ 1 - ρ ^ 2 * R ^ 2 := by
  have hsq : (ρ * R) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq.2 (by rwa [abs_one])
  nlinarith

/-- Exact norm scaling `‖saddleOp (negComonotoneQuad ρ R) z‖ = R * ‖z‖` when `0 ≤ R` and
`|ρ * R| ≤ 1`. -/
theorem norm_saddleOp_negComonotoneQuad {ρ R : ℝ} (hR : 0 ≤ R) (hρR : |ρ * R| ≤ 1)
    (z : WithLp 2 (ℝ × ℝ)) :
    ‖saddleOp (negComonotoneQuad ρ R) z‖ = R * ‖z‖ := by
  have hrad := Real.sq_sqrt (one_sub_sq_nonneg_of_abs_mul_le_one hρR)
  have hsq : ‖saddleOp (negComonotoneQuad ρ R) z‖ ^ 2 = (R * ‖z‖) ^ 2 := by
    rw [saddleOp_negComonotoneQuad, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    calc (ρ * R ^ 2 * z.fst + R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.snd) ^ 2 +
          (-R * Real.sqrt (1 - ρ ^ 2 * R ^ 2) * z.fst + ρ * R ^ 2 * z.snd) ^ 2
        = (ρ ^ 2 * R ^ 4 + R ^ 2 * Real.sqrt (1 - ρ ^ 2 * R ^ 2) ^ 2) *
            (z.fst ^ 2 + z.snd ^ 2) := by ring
      _ = (ρ ^ 2 * R ^ 4 + R ^ 2 * (1 - ρ ^ 2 * R ^ 2)) * (z.fst ^ 2 + z.snd ^ 2) := by
          rw [hrad]
      _ = (R * ‖z‖) ^ 2 := by
          rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).1 hsq

/-- Exact Lipschitz norm identity
`‖saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂‖ = R * ‖z₁ - z₂‖`
when `0 ≤ R` and `|ρ * R| ≤ 1`. -/
theorem norm_saddleOp_negComonotoneQuad_sub {ρ R : ℝ} (hR : 0 ≤ R) (hρR : |ρ * R| ≤ 1)
    (z₁ z₂ : WithLp 2 (ℝ × ℝ)) :
    ‖saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂‖ =
      R * ‖z₁ - z₂‖ := by
  rw [saddleOp_negComonotoneQuad_sub_eq, norm_saddleOp_negComonotoneQuad hR hρR]

/-- Exact comonotonicity inner-product identity: when `0 ≤ R` and `|ρ * R| ≤ 1`,
`⟪saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂, z₁ - z₂⟫ =
ρ * ‖saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂‖ ^ 2`. -/
theorem inner_saddleOp_negComonotoneQuad_sub {ρ R : ℝ} (hR : 0 ≤ R) (hρR : |ρ * R| ≤ 1)
    (z₁ z₂ : WithLp 2 (ℝ × ℝ)) :
    ⟪saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂, z₁ - z₂⟫ =
      ρ * ‖saddleOp (negComonotoneQuad ρ R) z₁ - saddleOp (negComonotoneQuad ρ R) z₂‖ ^ 2 := by
  rw [norm_saddleOp_negComonotoneQuad_sub hR hρR, saddleOp_negComonotoneQuad_sub_eq]
  set w := z₁ - z₂
  rw [saddleOp_negComonotoneQuad, WithLp.prod_inner_apply, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  ring

/-- For `0 ≤ R` and `|ρ * R| ≤ 1`, `negComonotoneQuad ρ R` is `R`-smooth. -/
theorem isSmoothSaddle_negComonotoneQuad {ρ R : ℝ} (hR : 0 ≤ R) (hρR : |ρ * R| ≤ 1) :
    IsSmoothSaddle R (negComonotoneQuad ρ R) := by
  rw [isSmoothSaddle_iff_lipschitz_saddleOp]
  refine ⟨hR, fun z ↦ (hasFDerivAt_negComonotoneQuad ρ R z).differentiableAt, fun z₁ z₂ ↦ ?_⟩
  exact (norm_saddleOp_negComonotoneQuad_sub hR hρR z₁ z₂).le

/-- For `0 ≤ R` and `|ρ * R| ≤ 1`, `saddleOp (negComonotoneQuad ρ R)` is `ρ`-comonotone. -/
theorem isComonotone_saddleOp_negComonotoneQuad {ρ R : ℝ} (hR : 0 ≤ R) (hρR : |ρ * R| ≤ 1) :
    IsComonotone ρ (saddleOp (negComonotoneQuad ρ R)) :=
  fun z₁ z₂ ↦ (inner_saddleOp_negComonotoneQuad_sub hR hρR z₁ z₂).symm.le

/-- `saddleOp (negComonotoneQuad ρ R)` vanishes at `0`. -/
@[simp, grind =]
theorem saddleOp_negComonotoneQuad_zero (ρ R : ℝ) :
    saddleOp (negComonotoneQuad ρ R) 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [saddleOp_negComonotoneQuad]

/-- For `0 < R` and `|ρ * R| ≤ 1`, `0` is the unique zero of `saddleOp (negComonotoneQuad ρ R)`. -/
theorem saddleOp_negComonotoneQuad_eq_zero_iff {ρ R : ℝ} (hR : 0 < R) (hρR : |ρ * R| ≤ 1)
    (z : WithLp 2 (ℝ × ℝ)) :
    saddleOp (negComonotoneQuad ρ R) z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have hn := congrArg norm h0
    rw [norm_saddleOp_negComonotoneQuad hR.le hρR, norm_zero, mul_eq_zero] at hn
    exact norm_eq_zero.1 (hn.resolve_left hR.ne')
  · rintro rfl
    exact saddleOp_negComonotoneQuad_zero ρ R

/-- Whenever `ρ < 0` and `0 < R`, `negComonotoneQuad ρ R` is not convex-concave. -/
theorem not_isConvexConcave_negComonotoneQuad {ρ R : ℝ} (hρ : ρ < 0) (hR : 0 < R) :
    ¬ IsConvexConcave (negComonotoneQuad ρ R) := by
  intro hcc
  have hconv := @(hcc.convexOn_fst 0).2 (-1 : ℝ) trivial (1 : ℝ) trivial
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, negComonotoneQuad_apply, WithLp.toLp_fst, WithLp.toLp_snd] at hconv
  have hneg : ρ * R ^ 2 < 0 := mul_neg_of_neg_of_pos hρ (sq_pos_of_pos hR)
  linarith

/-- Whenever `ρ < 0`, `0 < R`, and `|ρ * R| ≤ 1`, `saddleOp (negComonotoneQuad ρ R)` is not a
monotone operator. -/
theorem not_isMonotoneOperator_saddleOp_negComonotoneQuad {ρ R : ℝ} (hρ : ρ < 0) (hR : 0 < R)
    (hρR : |ρ * R| ≤ 1) :
    ¬ IsMonotoneOperator (saddleOp (negComonotoneQuad ρ R)) := by
  intro hmono
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hineq := hmono e₁ 0
  rw [inner_saddleOp_negComonotoneQuad_sub hR.le hρR e₁ 0,
    norm_saddleOp_negComonotoneQuad_sub hR.le hρR e₁ 0, sub_zero, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2] at hineq
  simp only [e₁, WithLp.toLp_fst, WithLp.toLp_snd, norm_one, norm_zero, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one] at hineq
  have hneg : ρ * R ^ 2 < 0 := mul_neg_of_neg_of_pos hρ (sq_pos_of_pos hR)
  linarith

/-- Concrete benchmark specialization (`ρ = -1 / 3`, `R = 1`): `negComonotoneQuad (-1 / 3) 1` is
`1`-smooth. -/
theorem isSmoothSaddle_negComonotoneQuad_example :
    IsSmoothSaddle 1 (negComonotoneQuad (-1 / 3) 1) :=
  isSmoothSaddle_negComonotoneQuad zero_le_one (by norm_num)

/-- Concrete benchmark specialization (`ρ = -1 / 3`, `R = 1`):
`saddleOp (negComonotoneQuad (-1 / 3) 1)` is `(-1 / 3)`-comonotone. -/
theorem isComonotone_saddleOp_negComonotoneQuad_example :
    IsComonotone (-1 / 3) (saddleOp (negComonotoneQuad (-1 / 3) 1)) :=
  isComonotone_saddleOp_negComonotoneQuad zero_le_one (by norm_num)

/-- Concrete benchmark specialization (`ρ = -1 / 3`, `R = 1`): `negComonotoneQuad (-1 / 3) 1` is
not convex-concave. -/
theorem not_isConvexConcave_negComonotoneQuad_example :
    ¬ IsConvexConcave (negComonotoneQuad (-1 / 3) 1) :=
  not_isConvexConcave_negComonotoneQuad (by norm_num) zero_lt_one

/-- Concrete benchmark specialization (`ρ = -1 / 3`, `R = 1`):
`saddleOp (negComonotoneQuad (-1 / 3) 1)` is not monotone. -/
theorem not_isMonotoneOperator_saddleOp_negComonotoneQuad_example :
    ¬ IsMonotoneOperator (saddleOp (negComonotoneQuad (-1 / 3) 1)) :=
  not_isMonotoneOperator_saddleOp_negComonotoneQuad (by norm_num) zero_lt_one (by norm_num)

end BenchmarkSaddleFunctions

end Papers.arxiv_2308_12359

end
