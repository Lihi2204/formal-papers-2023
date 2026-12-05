module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.AugmentedLagrangian
public import «Papers».arxiv_2306_03261.ProperMultiplier
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Function.L2Space
import «Papers».arxiv_2306_03261.StrongConvexity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# General Optimal Control Reformulation and Pointwise `L²(μ)` Box Constraints

Hilbert-space reformulation of quadratic tracking optimal control problems with linear state
equations and convex state/control constraints into the strongly convex model problem, closed-range
essential multiplier existence and proper multiplier reduction bridges for the stacked constraint
operator `u ↦ (L u, u)`, closedness, convexity, and empty interior of almost-everywhere `L²(μ)` box
sets under `L^∞(μ)` bounds, and existence and uniqueness of proper and essential Lagrange
multipliers for control-constrained problems.

## Main declarations

- `ocpConstraintSet`, `ocpCost`, `ocpReducedObj`, `ocpConstraintOp`: product constraint set,
  quadratic tracking cost, reduced control objective, and stacked constraint operator.
- `differentiable_ocpReducedObj`, `contDiff_ocpReducedObj`, `gradient_ocpReducedObj`,
  `isStronglyConvexGrad_ocpReducedObj`, `adjoint_ocpConstraintOp`, `isModelGlobalMinimizer_ocp_iff`,
  `existsUnique_ocp_optimal`: calculus, strong convexity, adjoint formula, and unique attainment.
- `surjective_adjoint_ocpConstraintOp`, `isClosed_range_ocpConstraintOp`,
  `existsUnique_isEssentialLagrangeMultiplier_ocpConstraintOp`,
  `isProperLagrangeMultiplier_ocpConstraintOp_stateOnly_iff`,
  `isProperLagrangeMultiplier_ocpConstraintOp_controlOnly_iff`: stacked operator bridges.
- `lpBoxSet`, `convex_lpBoxSet`, `isClosed_lpBoxSet`, `interior_lpBoxSet_eq_empty_of_memLp_upper`,
  `interior_lpBoxSet_eq_empty_of_memLp_lower`, `existsUnique_multiplier_lpBox_control_only`,
  `existsUnique_stacked_proper_multiplier_lpBox_control_only`: `L²(μ)` box sets and multipliers.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out Section 5 (`sec:OCP`, formalized extension
  from commented-out material: empty interior of `L²` box constraints and general model-problem
  reformulation; see `README.md#formalization-notes` on the stacked operator `Su = (Lu, u)`).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set MeasureTheory
open scoped ENNReal

public section

noncomputable section

/-- Product constraint set `Yad × Uad` inside `WithLp 2 (W × U)`. -/
def ocpConstraintSet {W U : Type*} (Yad : Set W) (Uad : Set U) : Set (WithLp 2 (W × U)) :=
  WithLp.toLp 2 '' (Yad ×ˢ Uad)

theorem ocpConstraintSet_def {W U : Type*} (Yad : Set W) (Uad : Set U) :
    ocpConstraintSet Yad Uad = WithLp.toLp 2 '' (Yad ×ˢ Uad) := by rfl

@[simp]
theorem mem_ocpConstraintSet_iff {W U : Type*} {Yad : Set W} {Uad : Set U}
    {p : WithLp 2 (W × U)} :
    p ∈ ocpConstraintSet Yad Uad ↔ (WithLp.ofLp p).1 ∈ Yad ∧ (WithLp.ofLp p).2 ∈ Uad := by
  simp only [ocpConstraintSet, Set.mem_image, Set.mem_prod]
  exact ⟨by rintro ⟨⟨y, u⟩, h, rfl⟩; exact h, fun h ↦ ⟨WithLp.ofLp p, h, rfl⟩⟩

theorem isClosed_ocpConstraintSet {W U : Type*} [SeminormedAddCommGroup W]
    [SeminormedAddCommGroup U] {Yad : Set W} {Uad : Set U}
    (hY : IsClosed Yad) (hU : IsClosed Uad) : IsClosed (ocpConstraintSet Yad Uad) := by
  have heq : ocpConstraintSet Yad Uad =
      (WithLp.prodContinuousLinearEquiv 2 ℤ W U) ⁻¹' (Yad ×ˢ Uad) := by ext p; simp [Set.mem_prod]
  exact heq ▸ (hY.prod hU).preimage (WithLp.prodContinuousLinearEquiv 2 ℤ W U).continuous

theorem convex_ocpConstraintSet {W U : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] {Yad : Set W} {Uad : Set U}
    (hY : Convex ℝ Yad) (hU : Convex ℝ Uad) : Convex ℝ (ocpConstraintSet Yad Uad) :=
  (hY.prod hU).linear_image (WithLp.prodContinuousLinearEquiv 2 ℝ W U).symm.toLinearMap

section ReducedObjective

variable {U W H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic tracking cost `(1 / 2) ‖ιW y - yd‖² + (α / 2) ‖u‖²` for state `y : W` embedded in
observation space `H` via `ιW`, target observation `yd : H`, and control `u : U`. -/
def ocpCost (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) (y : W) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖ιW y - yd‖ ^ 2 + (α / 2) * ‖u‖ ^ 2

omit [InnerProductSpace ℝ U] in
theorem ocpCost_def (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) :
    ocpCost (U := U) ιW yd α =
      fun (y : W) (u : U) ↦ (1 / 2 : ℝ) * ‖ιW y - yd‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 := by rfl

omit [InnerProductSpace ℝ U] in
@[simp]
theorem ocpCost_apply (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) (y : W) (u : U) :
    ocpCost ιW yd α y u = (1 / 2 : ℝ) * ‖ιW y - yd‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 := by rfl

/-- Reduced control objective `θ(u) = J(L u, u)` from substituting `y = L u` into `ocpCost`. -/
def ocpReducedObj (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) (u : U) : ℝ :=
  ocpCost ιW yd α (L u) u

theorem ocpReducedObj_def (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) :
    ocpReducedObj L ιW yd α = fun u ↦ ocpCost ιW yd α (L u) u := by rfl

@[simp]
theorem ocpReducedObj_apply (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) (u : U) :
    ocpReducedObj L ιW yd α u = (1 / 2 : ℝ) * ‖ιW (L u) - yd‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 := by rfl

private lemma hasFDerivAt_ocpReducedObj (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ)
    (u : U) :
    HasFDerivAt (ocpReducedObj L ιW yd α)
      ((1 / 2 : ℝ) • ((2 • innerSL ℝ (ιW (L u) - yd)).comp (ιW.comp L)) +
        (α / 2) • (2 • innerSL ℝ u)) u := by
  let A : U →L[ℝ] H := ιW.comp L
  have h1 : HasFDerivAt (fun x : U ↦ (1 / 2 : ℝ) * ‖A x - yd‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 • innerSL ℝ (A u - yd)).comp A)) u :=
    ((hasStrictFDerivAt_norm_sq (A u - yd)).hasFDerivAt.comp u
      (A.hasFDerivAt.sub_const yd)).const_mul (1 / 2 : ℝ)
  exact h1.add ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (α / 2))

/-- Fréchet differentiability of `ocpReducedObj`. -/
theorem differentiable_ocpReducedObj (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) :
    Differentiable ℝ (ocpReducedObj L ιW yd α) :=
  fun u ↦ (hasFDerivAt_ocpReducedObj L ιW yd α u).differentiableAt

/-- Continuous Fréchet differentiability (`C¹`) of `ocpReducedObj`. -/
theorem contDiff_ocpReducedObj (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) :
    ContDiff ℝ 1 (ocpReducedObj L ιW yd α) := by
  rw [ocpReducedObj_def]
  exact (contDiff_const.mul (((ιW.comp L).contDiff.sub contDiff_const).norm_sq (𝕜 := ℝ))).add
    (contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ)))

/-- Gradient formula `∇θ(u) = (ιW ∘ L)* (ιW(L u) - yd) + α • u` for `ocpReducedObj`. -/
theorem gradient_ocpReducedObj [CompleteSpace U] [CompleteSpace H]
    (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) (u : U) :
    gradient (ocpReducedObj L ιW yd α) u = (ιW.comp L).adjoint (ιW (L u) - yd) + α • u := by
  have hgrad := (differentiable_ocpReducedObj L ιW yd α u).hasGradientAt.hasFDerivAt
  have hfderiv := hasFDerivAt_ocpReducedObj L ιW yd α u
  apply ext_inner_right ℝ
  intro v
  have hv := DFunLike.congr_fun (hgrad.unique hfderiv) v
  simp only [toDual_apply_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at hv ⊢
  linarith

/-- Strong monotonicity of the gradient of `ocpReducedObj` with modulus `α`. -/
theorem isStronglyConvexGrad_ocpReducedObj [CompleteSpace U] [CompleteSpace H]
    (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ) :
    IsStronglyConvexGrad α (ocpReducedObj L ιW yd α) := by
  rw [isStronglyConvexGrad_iff]
  intro u v
  let A : U →L[ℝ] H := ιW.comp L
  rw [gradient_ocpReducedObj, gradient_ocpReducedObj]
  have hdiff : A.adjoint (A u - yd) + α • u - (A.adjoint (A v - yd) + α • v) =
      A.adjoint (A (u - v)) + α • (u - v) := by
    have hA : A u - yd - (A v - yd) = A (u - v) := by rw [sub_sub_sub_cancel_right, map_sub]
    rw [add_sub_add_comm, ← map_sub, hA, ← smul_sub]
  change α * ‖u - v‖ ^ 2 ≤
    ⟪u - v, (A.adjoint (A u - yd) + α • u) - (A.adjoint (A v - yd) + α • v)⟫_ℝ
  rw [hdiff, inner_add_right, ContinuousLinearMap.adjoint_inner_right, map_sub, ← map_sub A u v,
    real_inner_self_eq_norm_sq, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖A (u - v)‖]

end ReducedObjective

section StackedConstraintOperator

variable {U W H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Product constraint operator `u ↦ (L u, u)` mapping `U` into `WithLp 2 (W × U)`. -/
def ocpConstraintOp (L : U →L[ℝ] W) : U →L[ℝ] WithLp 2 (W × U) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W U).symm.toContinuousLinearMap ∘L
    (L.prod (ContinuousLinearMap.id ℝ U))

theorem ocpConstraintOp_def (L : U →L[ℝ] W) :
    ocpConstraintOp L =
      (WithLp.prodContinuousLinearEquiv 2 ℝ W U).symm.toContinuousLinearMap ∘L
        (L.prod (ContinuousLinearMap.id ℝ U)) := by rfl

@[simp]
theorem ocpConstraintOp_apply (L : U →L[ℝ] W) (u : U) :
    ocpConstraintOp L u = WithLp.toLp 2 (L u, u) := by rfl

/-- Adjoint formula `(ocpConstraintOp L)* (w, u) = L* w + u` on `WithLp 2 (W × U)`. -/
theorem adjoint_ocpConstraintOp [CompleteSpace U] [CompleteSpace W]
    (L : U →L[ℝ] W) (p : WithLp 2 (W × U)) :
    (ocpConstraintOp L).adjoint p = L.adjoint (WithLp.ofLp p).1 + (WithLp.ofLp p).2 := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ocpConstraintOp_apply, WithLp.prod_inner_apply,
    inner_add_right, ContinuousLinearMap.adjoint_inner_right]

@[simp]
theorem adjoint_ocpConstraintOp_zero_left [CompleteSpace U] [CompleteSpace W]
    (L : U →L[ℝ] W) (y : U) : (ocpConstraintOp L).adjoint (WithLp.toLp 2 (0, y)) = y := by
  rw [adjoint_ocpConstraintOp]; simp

/-- Surjectivity of `(ocpConstraintOp L)* : WithLp 2 (W × U) →L[ℝ] U` via `(0, y) ↦ y`. -/
theorem surjective_adjoint_ocpConstraintOp [CompleteSpace U] [CompleteSpace W]
    (L : U →L[ℝ] W) : Function.Surjective (ocpConstraintOp L).adjoint :=
  fun y ↦ ⟨WithLp.toLp 2 (0, y), adjoint_ocpConstraintOp_zero_left L y⟩

/-- Closedness of `range (ocpConstraintOp L)` in `WithLp 2 (W × U)` for every bounded `L`. -/
theorem isClosed_range_ocpConstraintOp [CompleteSpace U] [CompleteSpace W] (L : U →L[ℝ] W) :
    IsClosed ((ocpConstraintOp L).range : Set (WithLp 2 (W × U))) := by
  rw [← isClosed_range_adjoint_iff_isClosed_range,
    (surjective_adjoint_ocpConstraintOp L).range_eq]
  exact isClosed_univ

/-- Equivalence between `IsModelGlobalMinimizer` of the stacked reformulation and global optimality
of `(uStar, L uStar)` over `(u, y) ∈ Uad × Yad` with `y = L u`. -/
theorem isModelGlobalMinimizer_ocp_iff (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ)
    (Yad : Set W) (Uad : Set U) (uStar : U) :
    IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
      (ocpConstraintSet Yad Uad) uStar ↔
      uStar ∈ Uad ∧ L uStar ∈ Yad ∧
        ∀ u ∈ Uad, L u ∈ Yad → ocpCost ιW yd α (L uStar) uStar ≤ ocpCost ιW yd α (L u) u := by
  rw [isModelGlobalMinimizer_iff]
  simp only [ocpConstraintOp_apply, mem_ocpConstraintSet_iff]
  exact ⟨fun ⟨⟨hY, hU⟩, hmin⟩ ↦ ⟨hU, hY, fun u huU huY ↦ hmin u ⟨huY, huU⟩⟩,
    fun ⟨hU, hY, hmin⟩ ↦ ⟨⟨hY, hU⟩, fun u ⟨huY, huU⟩ ↦ hmin u huU huY⟩⟩

/-- Unique existence of the optimal control `uStar` for `α > 0` and closed convex feasible sets. -/
theorem existsUnique_ocp_optimal [CompleteSpace U] [CompleteSpace H]
    {L : U →L[ℝ] W} {ιW : W →L[ℝ] H} {yd : H} {α : ℝ} {Yad : Set W} {Uad : Set U}
    (hα : 0 < α) (hY_cl : IsClosed Yad) (hY_conv : Convex ℝ Yad)
    (hU_cl : IsClosed Uad) (hU_conv : Convex ℝ Uad) (hfeas : ∃ u ∈ Uad, L u ∈ Yad) :
    ∃! uStar : U, IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
      (ocpConstraintSet Yad Uad) uStar := by
  obtain ⟨u₀, hu₀U, hu₀Y⟩ := hfeas
  exact existsUnique_isModelGlobalMinimizer hα (isClosed_ocpConstraintSet hY_cl hU_cl)
    (convex_ocpConstraintSet hY_conv hU_conv) ⟨u₀, by simp [hu₀Y, hu₀U]⟩
    (differentiable_ocpReducedObj L ιW yd α) (isStronglyConvexGrad_ocpReducedObj L ιW yd α)

/-- Because `ocpConstraintOp L` always has closed range, the stacked reformulation `Su = (Lu, u)`
always admits a unique essential Lagrange multiplier in `WithLp 2 (W × U)` at its unique optimal
control `uStar` for any bounded `L : U →L[ℝ] W` and closed convex feasible `Yad, Uad` (`α > 0`). -/
theorem existsUnique_isEssentialLagrangeMultiplier_ocpConstraintOp
    [CompleteSpace U] [CompleteSpace W] [CompleteSpace H]
    {L : U →L[ℝ] W} {ιW : W →L[ℝ] H} {yd : H} {α : ℝ} {Yad : Set W} {Uad : Set U}
    (hα : 0 < α) (hY_cl : IsClosed Yad) (hY_conv : Convex ℝ Yad)
    (hU_cl : IsClosed Uad) (hU_conv : Convex ℝ Uad) (hfeas : ∃ u ∈ Uad, L u ∈ Yad) :
    ∃! uStar : U,
      IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
        (ocpConstraintSet Yad Uad) uStar ∧
      ∃! lamStar : WithLp 2 (W × U),
        IsEssentialLagrangeMultiplier (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
          (ocpConstraintSet Yad Uad) uStar lamStar := by
  obtain ⟨uStar, hMin, huUniq⟩ :=
    existsUnique_ocp_optimal hα hY_cl hY_conv hU_cl hU_conv hfeas (ιW := ιW) (yd := yd)
  obtain ⟨hdiff, hgrad⟩ :=
    differentiable_and_continuous_gradient_of_contDiff (contDiff_ocpReducedObj L ιW yd α)
  obtain ⟨lamStar, hELM⟩ :=
    exists_isEssentialLagrangeMultiplier_of_isClosed_range hα
      (isClosed_ocpConstraintSet hY_cl hU_cl) (convex_ocpConstraintSet hY_conv hU_conv)
      hdiff hgrad (isStronglyConvexGrad_ocpReducedObj L ιW yd α) hMin
      (isClosed_range_ocpConstraintOp L)
  refine ⟨uStar, ⟨hMin, ⟨lamStar, hELM, fun y hy ↦ isEssentialLagrangeMultiplier_unique hy hELM⟩⟩,
    fun u ⟨huMin, _⟩ ↦ huUniq u huMin⟩

private lemma eq_zero_of_forall_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} {C : ℝ} (h : ∀ u : E, ⟪v, u⟫_ℝ ≤ C) : v = 0 := by
  by_contra hv
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have ht := h (((|C| + 1) / ‖v‖ ^ 2) • v)
  rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hpos.ne'] at ht
  linarith [le_abs_self C]

/-- For pure state constraints (`Uad = Set.univ` with `Yad.Nonempty`), `(lam₁, lam₂)` is a stacked
proper Lagrange multiplier on `Yad × Set.univ` iff `lam₂ = 0` and `lam₁` is a proper multiplier for
`L` on `Yad`. -/
theorem isProperLagrangeMultiplier_ocpConstraintOp_stateOnly_iff [CompleteSpace U]
    (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ)
    {Yad : Set W} (hY : Yad.Nonempty) (uStar : U) (lam₁ : W) (lam₂ : U) :
    IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
      (ocpConstraintSet Yad Set.univ) uStar (WithLp.toLp 2 (lam₁, lam₂)) ↔
      lam₂ = 0 ∧ IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α) L Yad uStar lam₁ := by
  rw [isProperLagrangeMultiplier_iff, isProperLagrangeMultiplier_iff]
  constructor
  · rintro ⟨hstat, hdual⟩
    obtain ⟨y₀, hy₀⟩ := hY
    have hlam₂ : lam₂ = 0 := eq_zero_of_forall_inner_le (C := -⟪lam₁, y₀ - L uStar⟫_ℝ) fun u ↦ by
      have h := hdual (WithLp.toLp 2 (y₀, u + uStar)) (by simp [hy₀])
      simp only [ocpConstraintOp_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk,
        WithLp.prod_inner_apply, add_sub_cancel_right] at h
      linarith
    refine ⟨hlam₂, fun v ↦ by simpa [hlam₂, WithLp.prod_inner_apply] using hstat v, fun y hy ↦ ?_⟩
    simpa [hlam₂, ocpConstraintOp_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk,
      WithLp.prod_inner_apply] using hdual (WithLp.toLp 2 (y, uStar)) (by simp [hy])
  · rintro ⟨rfl, hstat, hdual⟩
    refine ⟨fun v ↦ by simpa [WithLp.prod_inner_apply] using hstat v, fun ζ hζ ↦ ?_⟩
    simpa [ocpConstraintOp_apply, WithLp.prod_inner_apply] using
      hdual (WithLp.ofLp ζ).1 (mem_ocpConstraintSet_iff.mp hζ).1

/-- For pure control constraints (`Yad = Set.univ` with `Uad.Nonempty`), `(lam₁, lam₂)` is a
stacked proper Lagrange multiplier on `Set.univ × Uad` iff `lam₁ = 0` and `lam₂` is a proper
multiplier for `Id` on `Uad`. -/
theorem isProperLagrangeMultiplier_ocpConstraintOp_controlOnly_iff [CompleteSpace U]
    (L : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) (α : ℝ)
    {Uad : Set U} (hU : Uad.Nonempty) (uStar : U) (lam₁ : W) (lam₂ : U) :
    IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
      (ocpConstraintSet Set.univ Uad) uStar (WithLp.toLp 2 (lam₁, lam₂)) ↔
      lam₁ = 0 ∧
        IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α) (ContinuousLinearMap.id ℝ U)
          Uad uStar lam₂ := by
  rw [isProperLagrangeMultiplier_iff, isProperLagrangeMultiplier_iff]
  constructor
  · rintro ⟨hstat, hdual⟩
    obtain ⟨u₀, hu₀⟩ := hU
    have hlam₁ : lam₁ = 0 := eq_zero_of_forall_inner_le (C := -⟪lam₂, u₀ - uStar⟫_ℝ) fun w ↦ by
      have h := hdual (WithLp.toLp 2 (w + L uStar, u₀)) (by simp [hu₀])
      simp only [ocpConstraintOp_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk,
        WithLp.prod_inner_apply, add_sub_cancel_right] at h
      linarith
    refine ⟨hlam₁, fun v ↦ by simpa [hlam₁, WithLp.prod_inner_apply] using hstat v, fun u hu ↦ ?_⟩
    simpa [hlam₁, ocpConstraintOp_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk,
      WithLp.prod_inner_apply] using hdual (WithLp.toLp 2 (L uStar, u)) (by simp [hu])
  · rintro ⟨rfl, hstat, hdual⟩
    refine ⟨fun v ↦ by simpa [WithLp.prod_inner_apply] using hstat v, fun ζ hζ ↦ ?_⟩
    simpa [ocpConstraintOp_apply, WithLp.prod_inner_apply] using
      hdual (WithLp.ofLp ζ).2 (mem_ocpConstraintSet_iff.mp hζ).2

end StackedConstraintOperator

section ControlConstraintsAndLpBox

/-- Pointwise almost-everywhere box set `{f ∈ Lp ℝ 2 μ | a ≤ᵐ[μ] f ∧ f ≤ᵐ[μ] b}` in `L²(μ)`. -/
def lpBoxSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ) : Set (Lp ℝ 2 μ) :=
  {f : Lp ℝ 2 μ | (∀ᵐ x ∂μ, a x ≤ f x) ∧ (∀ᵐ x ∂μ, f x ≤ b x)}

theorem lpBoxSet_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ) :
    lpBoxSet μ a b = {f : Lp ℝ 2 μ | (∀ᵐ x ∂μ, a x ≤ f x) ∧ (∀ᵐ x ∂μ, f x ≤ b x)} := by rfl

@[simp]
theorem mem_lpBoxSet_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : Ω → ℝ}
    {f : Lp ℝ 2 μ} :
    f ∈ lpBoxSet μ a b ↔ (∀ᵐ x ∂μ, a x ≤ f x) ∧ (∀ᵐ x ∂μ, f x ≤ b x) := by rfl

/-- Convexity of the almost-everywhere box set `lpBoxSet μ a b` in `Lp ℝ 2 μ`. -/
theorem convex_lpBoxSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ) :
    Convex ℝ (lpBoxSet μ a b) := by
  intro f hf g hg s t hs ht hst
  rw [mem_lpBoxSet_iff] at hf hg ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (s • f) (t • g), Lp.coeFn_smul s f, Lp.coeFn_smul t g,
      hf.1, hg.1] with x hx_add hx_sf hx_tg hfx hgx
    rw [hx_add, Pi.add_apply, hx_sf, hx_tg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : a x = s * a x + t * a x := by rw [← add_mul, hst, one_mul]
    nlinarith
  · filter_upwards [Lp.coeFn_add (s • f) (t • g), Lp.coeFn_smul s f, Lp.coeFn_smul t g,
      hf.2, hg.2] with x hx_add hx_sf hx_tg hfx hgx
    rw [hx_add, Pi.add_apply, hx_sf, hx_tg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : b x = s * b x + t * b x := by rw [← add_mul, hst, one_mul]
    nlinarith

/-- Closedness of the almost-everywhere box set `lpBoxSet μ a b` in `Lp ℝ 2 μ`. -/
theorem isClosed_lpBoxSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ) :
    IsClosed (lpBoxSet μ a b) := by
  apply IsSeqClosed.isClosed
  intro seq g hmem htend
  obtain ⟨ns, -, hae_tend⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hae_lo : ∀ᵐ x ∂μ, ∀ k : ℕ, a x ≤ seq (ns k) x :=
    ae_all_iff.mpr fun k ↦ (mem_lpBoxSet_iff.mp (hmem (ns k))).1
  have hae_hi : ∀ᵐ x ∂μ, ∀ k : ℕ, seq (ns k) x ≤ b x :=
    ae_all_iff.mpr fun k ↦ (mem_lpBoxSet_iff.mp (hmem (ns k))).2
  rw [mem_lpBoxSet_iff]
  exact ⟨by filter_upwards [hae_tend, hae_lo] with x ht hl using ge_of_tendsto' ht hl,
    by filter_upwards [hae_tend, hae_hi] with x ht hh using le_of_tendsto' ht hh⟩

/-- Under nonzero atomless `μ`, `b ∈ L^∞(μ)` implies `interior (lpBoxSet μ a b) = ∅`. -/
theorem interior_lpBoxSet_eq_empty_of_isAtomless_memLp_upper
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsAtomless μ] [NeZero μ]
    (a : Ω → ℝ) {b : Ω → ℝ} (hb : MemLp b ∞ μ) : interior (lpBoxSet μ a b) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  have hpos_univ : 0 < μ Set.univ :=
    pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
  obtain ⟨A, hA, -, hA_pos, hA_fin⟩ :=
    isSemifinite_iff.mp (inferInstance : IsSemifinite μ) MeasurableSet.univ hpos_univ
  let f₀ : Ω → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_ae : (f : Ω → ℝ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hex_k : ∃ k : ℕ, 0 < μ (A ∩ {x | -(k : ℝ) ≤ f₀ x}) := by
    by_contra! hzero
    have hcov : A = ⋃ k : ℕ, A ∩ {x | -(k : ℝ) ≤ f₀ x} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hxA ↦ ?_, fun ⟨_, hxA, _⟩ ↦ hxA⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (-f₀ x)
      exact ⟨k, hxA, by change -(k : ℝ) ≤ _; linarith⟩
    exact hA_pos.ne' (hcov ▸ measure_iUnion_null fun k ↦ le_antisymm (hzero k) zero_le)
  obtain ⟨k, hk_pos⟩ := hex_k
  let E : Set Ω := A ∩ {x | -(k : ℝ) ≤ f₀ x}
  have hE : MeasurableSet E := hA.inter (measurableSet_le measurable_const hf₀_meas)
  have hE_fin : μ E < ∞ := (measure_mono Set.inter_subset_left).trans_lt hA_fin
  let M : ℝ := (eLpNorm b ∞ μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let δ : ℝ := M + (k : ℝ) + 1
  have hδ_pos : 0 < δ := by positivity
  let r : ℝ := (ε / (2 * δ)) ^ 2
  have hr_pos : 0 < r := by positivity
  obtain ⟨B, hB, hBE, hB_pos, hB_le⟩ :=
    IsAtomless.exists_subset_measure_pos_le hE hk_pos hE_fin (ENNReal.ofReal_pos.mpr hr_pos)
  have hB_fin : μ B ≠ ∞ := ((measure_mono hBE).trans_lt hE_fin).ne
  let w : Lp ℝ 2 μ := indicatorConstLp 2 hB hB_fin δ
  have hw_norm : ‖w‖ < ε := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg hδ_pos.le,
      ENNReal.toReal_ofNat]
    have hBr : μ.real B ≤ r := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hr_pos.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le
    have hsqrt : (μ.real B) ^ (1 / 2 : ℝ) ≤ ε / (2 * δ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hBr).trans_eq (Real.sqrt_sq (by positivity))
    calc
      δ * (μ.real B) ^ (1 / 2 : ℝ) ≤ δ * (ε / (2 * δ)) := mul_le_mul_of_nonneg_left hsqrt hδ_pos.le
      _ = ε / 2 := by field_simp [hδ_pos.ne']
      _ < ε := half_lt_self hε
  have hg_hi : ∀ᵐ x ∂μ, (f + w) x ≤ b x :=
    (mem_lpBoxSet_iff.mp (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hw_norm))).2
  have hb_ae : ∀ᵐ x ∂μ, b x ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hb.aestronglyMeasurable] at hx
    have hx' := ENNReal.toReal_mono hb.eLpNorm_ne_top hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hx'
    exact (le_abs_self _).trans hx'
  have hnotB : ∀ᵐ x ∂μ, x ∉ B := by
    filter_upwards [Lp.coeFn_add f w, hf_ae,
      indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hB_fin) (c := δ), hg_hi, hb_ae] with
      x hx_add hx_f hx_w hx_hi hx_b hxB
    have hfk : -(k : ℝ) ≤ f₀ x := (hBE hxB).2
    have hgx : (f + w) x = f₀ x + δ := by
      rw [hx_add, Pi.add_apply, hx_f, hx_w, Set.indicator_of_mem hxB]
    linarith [hgx]
  have hcompl : {x : Ω | ¬ x ∉ B} = B := by ext x; simp
  exact hB_pos.ne' (by simpa [ae_iff, hcompl] using hnotB)

/-- Under nonzero atomless `μ`, `a ∈ L^∞(μ)` implies `interior (lpBoxSet μ a b) = ∅`. -/
theorem interior_lpBoxSet_eq_empty_of_isAtomless_memLp_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsAtomless μ] [NeZero μ]
    {a : Ω → ℝ} (ha : MemLp a ∞ μ) (b : Ω → ℝ) : interior (lpBoxSet μ a b) = ∅ := by
  let e := (ContinuousLinearEquiv.neg ℝ : Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 μ).toHomeomorph
  have hpre : lpBoxSet μ a b = e ⁻¹' lpBoxSet μ (-b) (-a) := by
    ext f; change f ∈ lpBoxSet μ a b ↔ -f ∈ lpBoxSet μ (-b) (-a)
    simp only [mem_lpBoxSet_iff, Pi.neg_apply]
    exact ⟨fun ⟨hlo, hhi⟩ ↦
      ⟨by filter_upwards [Lp.coeFn_neg f, hhi] with x hx hfx using by
            rw [hx, Pi.neg_apply]; linarith,
       by filter_upwards [Lp.coeFn_neg f, hlo] with x hx hfx using by
            rw [hx, Pi.neg_apply]; linarith⟩,
      fun ⟨hlo, hhi⟩ ↦
      ⟨by filter_upwards [Lp.coeFn_neg f, hhi] with x hx hfx using by
            rw [hx, Pi.neg_apply] at hfx; linarith,
       by filter_upwards [Lp.coeFn_neg f, hlo] with x hx hfx using by
            rw [hx, Pi.neg_apply] at hfx; linarith⟩⟩
  rw [hpre, ← e.preimage_interior,
    interior_lpBoxSet_eq_empty_of_isAtomless_memLp_upper (-b) ha.neg, Set.preimage_empty]

/-- Standard Borel specialization: `b ∈ L^∞(μ)` implies `interior (lpBoxSet μ a b) = ∅`. -/
theorem interior_lpBoxSet_eq_empty_of_memLp_upper {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [SigmaFinite μ] [NullSingletonClass μ] [NeZero μ]
    (a : Ω → ℝ) {b : Ω → ℝ} (hb : MemLp b ∞ μ) : interior (lpBoxSet μ a b) = ∅ := by
  have : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact interior_lpBoxSet_eq_empty_of_isAtomless_memLp_upper a hb

/-- Standard Borel specialization: `a ∈ L^∞(μ)` implies `interior (lpBoxSet μ a b) = ∅`. -/
theorem interior_lpBoxSet_eq_empty_of_memLp_lower {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [SigmaFinite μ] [NullSingletonClass μ] [NeZero μ]
    {a : Ω → ℝ} (ha : MemLp a ∞ μ) (b : Ω → ℝ) : interior (lpBoxSet μ a b) = ∅ := by
  have : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact interior_lpBoxSet_eq_empty_of_isAtomless_memLp_lower ha b

/-- For control constraints only (`S = Id` on `U`), Robinson's condition holds automatically at
`uStar`, and `-∇(ocpReducedObj L ιW yd α)(uStar)` is the unique proper and essential multiplier. -/
theorem existsUnique_proper_and_essential_multiplier_control_only
    {U W H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : U →L[ℝ] W} {ιW : W →L[ℝ] H} {yd : H} {α : ℝ} {Uad : Set U} {uStar : U}
    (hα : 0 < α) (hU_conv : Convex ℝ Uad)
    (hMin : IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (.id ℝ U) Uad uStar) :
    let θ := ocpReducedObj L ιW yd α; let S := ContinuousLinearMap.id ℝ U
    IsRobinsonCondition S uStar Uad ∧
      IsProperLagrangeMultiplier θ S Uad uStar (-gradient θ uStar) ∧
      IsEssentialLagrangeMultiplier θ S Uad uStar (-gradient θ uStar) ∧
      (∀ lam : U, IsProperLagrangeMultiplier θ S Uad uStar lam → lam = -gradient θ uStar) ∧
      (∀ lam : U, IsEssentialLagrangeMultiplier θ S Uad uStar lam → lam = -gradient θ uStar) := by
  let θ := ocpReducedObj L ιW yd α; let S := ContinuousLinearMap.id ℝ U
  have hVar := (isModelGlobalMinimizer_iff_gradient_nonneg (le_of_lt hα) hU_conv
    (differentiable_ocpReducedObj L ιW yd α) (isStronglyConvexGrad_ocpReducedObj L ιW yd α)).mp hMin
  have hProper : IsProperLagrangeMultiplier θ S Uad uStar (-gradient θ uStar) :=
    isProperLagrangeMultiplier_iff.mpr
      ⟨fun v ↦ by simp [S], fun ζ hζ ↦ by rw [inner_neg_left, neg_neg]; exact hVar.2 ζ hζ⟩
  have hKer : LinearMap.ker S.adjoint.toLinearMap = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range,
      LinearMap.range_eq_top.mpr Function.surjective_id, Submodule.top_orthogonal_eq_bot]
  have hELM : IsEssentialLagrangeMultiplier θ S Uad uStar (-gradient θ uStar) :=
    isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot hKer hProper
  exact ⟨isRobinsonCondition_iff.mpr fun x ↦ ⟨x, 0, uStar, le_rfl, hVar.1, by simp⟩,
    hProper, hELM,
    fun lam hlam ↦ isProperLagrangeMultiplier_unique_of_ker_adjoint_eq_bot hKer hlam hProper,
    fun lam hlam ↦ isEssentialLagrangeMultiplier_unique hlam hELM⟩

/-- Specialization to `U = Lp ℝ 2 μ` with nonempty box control constraints `lpBoxSet μ ua ub`. -/
theorem existsUnique_multiplier_lpBox_control_only {Ω W H : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Lp ℝ 2 μ →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) {α : ℝ} (hα : 0 < α)
    (ua ub : Ω → ℝ) (hfeas : (lpBoxSet μ ua ub).Nonempty) :
    ∃! uStar : Lp ℝ 2 μ,
      IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (.id ℝ (Lp ℝ 2 μ)) (lpBoxSet μ ua ub) uStar ∧
      (∃! lamBar : Lp ℝ 2 μ, IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α)
        (.id ℝ (Lp ℝ 2 μ)) (lpBoxSet μ ua ub) uStar lamBar) ∧
      (∃! lamStar : Lp ℝ 2 μ, IsEssentialLagrangeMultiplier (ocpReducedObj L ιW yd α)
        (.id ℝ (Lp ℝ 2 μ)) (lpBoxSet μ ua ub) uStar lamStar) := by
  let θ := ocpReducedObj L ιW yd α
  obtain ⟨uStar, huMin, huUniq⟩ :=
    existsUnique_isModelGlobalMinimizer hα (isClosed_lpBoxSet μ ua ub) (convex_lpBoxSet μ ua ub)
      hfeas (differentiable_ocpReducedObj L ιW yd α)
      (isStronglyConvexGrad_ocpReducedObj L ιW yd α) (S := .id ℝ (Lp ℝ 2 μ))
  obtain ⟨-, hProper, hELM, hPropUniq, hELMUniq⟩ :=
    existsUnique_proper_and_essential_multiplier_control_only hα (convex_lpBoxSet μ ua ub) huMin
  exact ⟨uStar, ⟨huMin, ⟨-gradient θ uStar, hProper, hPropUniq⟩,
    ⟨-gradient θ uStar, hELM, hELMUniq⟩⟩, fun u ⟨huMin', _, _⟩ ↦ huUniq u huMin'⟩

/-- Stacked-operator counterpart of `existsUnique_multiplier_lpBox_control_only`: `(0, -∇θ(uStar))`
is the unique stacked proper Lagrange multiplier in `WithLp 2 (W × Lp ℝ 2 μ)`. -/
theorem existsUnique_stacked_proper_multiplier_lpBox_control_only {Ω W H : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Lp ℝ 2 μ →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) {α : ℝ} (hα : 0 < α)
    (ua ub : Ω → ℝ) (hfeas : (lpBoxSet μ ua ub).Nonempty) :
    ∃! uStar : Lp ℝ 2 μ,
      IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
        (ocpConstraintSet Set.univ (lpBoxSet μ ua ub)) uStar ∧
      ∃! pBar : WithLp 2 (W × Lp ℝ 2 μ),
        IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
          (ocpConstraintSet Set.univ (lpBoxSet μ ua ub)) uStar pBar := by
  obtain ⟨uStar, ⟨huMinId, ⟨lamBar, hPropId, hPropIdUniq⟩, -⟩, huUniq⟩ :=
    existsUnique_multiplier_lpBox_control_only μ L ιW yd hα ua ub hfeas
  have hMinEq : ∀ u : Lp ℝ 2 μ,
      IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
        (ocpConstraintSet Set.univ (lpBoxSet μ ua ub)) u ↔
      IsModelGlobalMinimizer (ocpReducedObj L ιW yd α) (.id ℝ (Lp ℝ 2 μ)) (lpBoxSet μ ua ub) u :=
    fun u ↦ by simp [isModelGlobalMinimizer_iff]
  have hPropStack : IsProperLagrangeMultiplier (ocpReducedObj L ιW yd α) (ocpConstraintOp L)
      (ocpConstraintSet Set.univ (lpBoxSet μ ua ub)) uStar (WithLp.toLp 2 (0, lamBar)) :=
    (isProperLagrangeMultiplier_ocpConstraintOp_controlOnly_iff L ιW yd α hfeas uStar 0 lamBar).mpr
      ⟨rfl, hPropId⟩
  refine ⟨uStar, ⟨(hMinEq uStar).mpr huMinId, ⟨WithLp.toLp 2 (0, lamBar), hPropStack, ?_⟩⟩,
    fun u ⟨huMin, _⟩ ↦ huUniq u ⟨(hMinEq u).mp huMin, ?_⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ :=
      (isProperLagrangeMultiplier_ocpConstraintOp_controlOnly_iff L ιW yd α hfeas uStar
        (WithLp.ofLp p).1 (WithLp.ofLp p).2).mp hp
    exact WithLp.ofLp_injective 2 (Prod.ext hp1 (hPropIdUniq _ hp2))
  · obtain ⟨-, hP, hE, hPU, hEU⟩ :=
      existsUnique_proper_and_essential_multiplier_control_only hα (convex_lpBoxSet μ ua ub)
        ((hMinEq u).mp huMin)
    exact ⟨⟨_, hP, hPU⟩, ⟨_, hE, hEU⟩⟩

end ControlConstraintsAndLpBox

end

end

end Papers.arxiv_2306_03261
