module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2306_04208.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Bregman Distances and Nonseparable Splitting Assumptions

This module formalizes Section 2.3, Problem `(1.1)`, and standing Assumptions 3.1 and 3.2 of
Chenzheng Guo and Jing Zhao (`arXiv:2306.04208v1`).

## Main declarations

- Convexity, strong convexity, and Bregman distances:
  `IsExtendedConvex`, `IsExtendedStrongConvex`, `strongConvexOn_iff_convexOn_sub_half_norm_sq`,
  `convexOn_univ_iff_forall_inner_le`, `strongConvexOn_univ_iff_forall_inner_add_sq_le`,
  `bregmanDivergence_eq_sub_inner_gradient`, `bregmanDivergence_nonneg_of_convexOn`,
  `bregmanDivergence_ge_half_theta_norm_sq`, `erealBregmanDiv_eq_sub_inner_gradient`,
  `erealBregmanDiv_nonneg_of_isExtendedConvex`, `erealBregmanDiv_ge_half_theta_norm_sq`.
- Nonconvex nonseparable objective and standing hypotheses: `objectiveL`, `realObjectiveL`,
  `partialSubdiffX`, `partialSubdiffY`, `IsBregmanSplitting`, `descentModulus`,
  `IsRegularCoupledSplitting`.

## Source correspondence

- `ABPLM.tex`:
  - Problem `(1.1)` (`\label{MP}`, lines 67–73): `objectiveL`, `realObjectiveL`.
  - Section 2.3 & Definition 2.4 (`\label{Defbreg}`, lines 295–329):
    `IsExtendedConvex`, `IsExtendedStrongConvex`, `convexOn_univ_iff_forall_inner_le`,
    `strongConvexOn_univ_iff_forall_inner_add_sq_le`, `bregmanDivergence_eq_sub_inner_gradient`,
    `bregmanDivergence_nonneg_of_convexOn`, `bregmanDivergence_ge_half_theta_norm_sq`,
    `erealBregmanDiv_eq_sub_inner_gradient`, `erealBregmanDiv_nonneg_of_isExtendedConvex`,
    `erealBregmanDiv_ge_half_theta_norm_sq`.
  - Assumption 3.1 (`\label{Assumption31}`, lines 351–378):
    `IsBregmanSplitting`, `descentModulus`.
  - Assumption 3.2 (`\label{Assumption32}`, lines 612–625): `IsRegularCoupledSplitting`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3–4 items).
-/

public section

namespace Optimization

open scoped InnerProductSpace

/-- Extended-real Bregman divergence `D_ϕ(x, y)` of `ϕ : E → EReal`, defined as the Bregman
divergence of its real part `z ↦ (ϕ z).toReal`. -/
@[expose]
noncomputable def erealBregmanDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϕ : E → EReal) (x y : E) : ℝ :=
  bregmanDivergence (fun z ↦ (ϕ z).toReal) x y

private theorem erealBregmanDiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϕ : E → EReal) (x y : E) :
    erealBregmanDiv ϕ x y = bregmanDivergence (fun z ↦ (ϕ z).toReal) x y :=
  rfl

private theorem erealBregmanDiv_eq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ϕ : H → EReal} {y : H}
    (hdiff : DifferentiableAt ℝ (fun z ↦ (ϕ z).toReal) y) (x : H) :
    erealBregmanDiv ϕ x y =
      (ϕ x).toReal - (ϕ y).toReal - ⟪gradient (fun z ↦ (ϕ z).toReal) y, x - y⟫_ℝ := by
  rw [erealBregmanDiv_def, hdiff.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x,
    InnerProductSpace.toDual_apply_apply]

end Optimization

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Convexity, Strong Convexity, and Bregman Distance -/

section Bregman

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convexity of an extended-real function `f : H → EReal` in the sense of Section 2.3:
`f` never takes `-∞`, `effDom f` is convex, and `x ↦ (f x).toReal` is convex on `effDom f`. -/
def IsExtendedConvex (f : H → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal)

theorem isExtendedConvex_def (f : H → EReal) :
    IsExtendedConvex f = ((∀ x, f x ≠ ⊥) ∧ ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal)) := by
  rfl

@[simp, grind =]
theorem isExtendedConvex_iff {f : H → EReal} :
    IsExtendedConvex f ↔ (∀ x, f x ≠ ⊥) ∧ ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) := by
  rfl

/-- `θ`-strong convexity (`θ > 0`) of an extended-real function `f : H → EReal` on `effDom f`
(Section 2.3, lines 300–302). -/
def IsExtendedStrongConvex (θ : ℝ) (f : H → EReal) : Prop :=
  0 < θ ∧ (∀ x, f x ≠ ⊥) ∧ StrongConvexOn (effDom f) θ (fun x ↦ (f x).toReal)

theorem isExtendedStrongConvex_def (θ : ℝ) (f : H → EReal) :
    IsExtendedStrongConvex θ f =
      (0 < θ ∧ (∀ x, f x ≠ ⊥) ∧ StrongConvexOn (effDom f) θ (fun x ↦ (f x).toReal)) := by
  rfl

@[simp, grind =]
theorem isExtendedStrongConvex_iff {θ : ℝ} {f : H → EReal} :
    IsExtendedStrongConvex θ f ↔
      0 < θ ∧ (∀ x, f x ≠ ⊥) ∧ StrongConvexOn (effDom f) θ (fun x ↦ (f x).toReal) := by
  rfl

/-- Equivalence of `θ`-strong convexity of `ϕ : H → ℝ` on `S` with convexity of
`x ↦ ϕ(x) - (θ / 2) * ‖x‖ ^ 2` on `S` (Section 2.3, line 300). -/
theorem strongConvexOn_iff_convexOn_sub_half_norm_sq {S : Set H} {θ : ℝ} {ϕ : H → ℝ} :
    StrongConvexOn S θ ϕ ↔ ConvexOn ℝ S (fun x ↦ ϕ x - (θ / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]

/-- First-order gradient characterization of convexity for a differentiable function `ϕ : H → ℝ`
(Section 2.3, lines 304–306). -/
theorem convexOn_univ_iff_forall_inner_le [CompleteSpace H] {ϕ : H → ℝ}
    (hdiff : Differentiable ℝ ϕ) :
    ConvexOn ℝ Set.univ ϕ ↔ ∀ x y : H, ϕ y + ⟪gradient ϕ y, x - y⟫_ℝ ≤ ϕ x := by
  rw [convexOn_univ_iff_bregmanDivergence_nonneg hdiff]
  refine forall₂_congr fun x y ↦ ?_
  rw [(hdiff y).hasGradientAt.hasFDerivAt.bregmanDivergence_eq x,
    InnerProductSpace.toDual_apply_apply]
  exact sub_nonneg.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- First-order gradient characterization of `θ`-strong convexity for a differentiable function
`ϕ : H → ℝ` (Section 2.3, lines 306–308). -/
theorem strongConvexOn_univ_iff_forall_inner_add_sq_le [CompleteSpace H] {θ : ℝ} {ϕ : H → ℝ}
    (hdiff : Differentiable ℝ ϕ) :
    StrongConvexOn Set.univ θ ϕ ↔
      ∀ x y : H, ϕ y + ⟪gradient ϕ y, x - y⟫_ℝ + (θ / 2) * ‖x - y‖ ^ 2 ≤ ϕ x := by
  have hsub_diff : ∀ y : H, HasFDerivAt (fun z ↦ ϕ z - (θ / 2) * ‖z‖ ^ 2)
      (innerSL ℝ (gradient ϕ y - θ • y)) y := fun y ↦ by
    have h1 := (hdiff y).hasGradientAt.hasFDerivAt
    have h2 := (hasFDerivAt_half_norm_sq y).const_mul θ
    have heq : (fun z : H ↦ ϕ z - (θ / 2) * ‖z‖ ^ 2) =
        fun z : H ↦ ϕ z - θ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by ext z; ring
    rw [heq]
    convert h1.sub h2 using 1
    ext v
    change ⟪gradient ϕ y - θ • y, v⟫_ℝ = ⟪gradient ϕ y, v⟫_ℝ - θ * ⟪y, v⟫_ℝ
    rw [inner_sub_left, real_inner_smul_left]
  rw [strongConvexOn_iff_convexOn_sub_half_norm_sq,
    convexOn_univ_iff_bregmanDivergence_nonneg fun y ↦ (hsub_diff y).differentiableAt]
  refine forall₂_congr fun x y ↦ ?_
  rw [(hsub_diff y).bregmanDivergence_eq x]
  have hinner : (innerSL ℝ (gradient ϕ y - θ • y)) (x - y) =
      ⟪gradient ϕ y, x - y⟫_ℝ - θ * ⟪y, x - y⟫_ℝ := by
    change ⟪gradient ϕ y - θ • y, x - y⟫_ℝ = _
    rw [inner_sub_left, real_inner_smul_left]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 - 2 * ⟪y, x - y⟫_ℝ := by
    have hx : ‖x‖ ^ 2 = ‖y + (x - y)‖ ^ 2 := by congr 1; abel_nf
    have hexp : ‖y + (x - y)‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (y) (x - y), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  rw [hinner, hnorm]
  constructor <;> intro h <;> linarith

/-- Inner-product expression for the Bregman distance `D_ϕ(x, y) = ϕ(x) - ϕ(y) - ⟨∇ϕ(y), x - y⟩`
at a point of differentiability `y` (Definition 2.4). -/
theorem bregmanDivergence_eq_sub_inner_gradient [CompleteSpace H] {ϕ : H → ℝ} {y : H}
    (hy : DifferentiableAt ℝ ϕ y) (x : H) :
    bregmanDivergence ϕ x y = ϕ x - ϕ y - ⟪gradient ϕ y, x - y⟫_ℝ := by
  rw [hy.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x, InnerProductSpace.toDual_apply_apply]

/-- Nonnegativity of `bregmanDivergence ϕ x y` for a convex function differentiable at `y ∈ S`. -/
theorem bregmanDivergence_nonneg_of_convexOn {S : Set H} {ϕ : H → ℝ} {x y : H}
    (hϕ : ConvexOn ℝ S ϕ) (hx : x ∈ S) (hy : y ∈ S) (hdiff : DifferentiableAt ℝ ϕ y) :
    0 ≤ bregmanDivergence ϕ x y := by
  have hsc : StrongConvexOn S 0 ϕ := by
    rwa [strongConvexOn_iff_convexOn_sub_half_norm_sq,
      show (fun z : H ↦ ϕ z - (0 / 2 : ℝ) * ‖z‖ ^ 2) = ϕ by ext z; ring]
  simpa using Optimization.bregmanDivergence_ge_half_mul_norm_sq hsc hx hy hdiff

/-- Quadratic lower bound `D_ϕ(x, y) ≥ (θ / 2) * ‖x - y‖ ^ 2` for a `θ`-strongly convex potential
`ϕ` differentiable at `y` (eq. `(2.1)`). -/
theorem bregmanDivergence_ge_half_theta_norm_sq {S : Set H} {ϕ : H → ℝ} {θ : ℝ} {x y : H}
    (hϕ : StrongConvexOn S θ ϕ) (hx : x ∈ S) (hy : y ∈ S) (hdiff : DifferentiableAt ℝ ϕ y) :
    (θ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence ϕ x y :=
  Optimization.bregmanDivergence_ge_half_mul_norm_sq hϕ hx hy hdiff

/-- Quadratic upper bound `D_ϕ(x, y) ≤ (η / 2) * ‖x - y‖ ^ 2` when `ϕ` has `η`-Lipschitz
gradient. -/
theorem bregmanDivergence_le_half_eta_norm_sq [CompleteSpace H] {ϕ : H → ℝ} {η : ℝ}
    (hdiff : Differentiable ℝ ϕ)
    (hlip : ∀ u v : H, ‖gradient ϕ u - gradient ϕ v‖ ≤ η * ‖u - v‖) (x y : H) :
    bregmanDivergence ϕ x y ≤ (η / 2) * ‖x - y‖ ^ 2 := by
  rw [bregmanDivergence_eq_sub_inner_gradient (hdiff y) x]
  have hdesc := descent_lemma hdiff hlip x y
  rw [real_inner_comm (gradient ϕ y) (x - y)] at hdesc
  linarith

/-- Extended-real Bregman distance formula `D_ϕ(x, y) = ϕ(x) - ϕ(y) - ⟨∇ϕ(y), x - y⟩` on
`dom ϕ × int dom ϕ` (Definition 2.4). -/
theorem erealBregmanDiv_eq_sub_inner_gradient [CompleteSpace H] {ϕ : H → EReal} {y : H}
    (hdiff : DifferentiableAt ℝ (fun z ↦ (ϕ z).toReal) y) (x : H) :
    Optimization.erealBregmanDiv ϕ x y =
      (ϕ x).toReal - (ϕ y).toReal - ⟪gradient (fun z ↦ (ϕ z).toReal) y, x - y⟫_ℝ :=
  Optimization.erealBregmanDiv_eq_inner hdiff x

/-- Nonnegativity `0 ≤ D_ϕ(x, y)` on `(effDom ϕ) × interior (effDom ϕ)` for an extended-real convex
potential (Definition 2.4). -/
theorem erealBregmanDiv_nonneg_of_isExtendedConvex {ϕ : H → EReal} {x y : H}
    (hϕ : IsExtendedConvex ϕ) (hx : x ∈ effDom ϕ) (hy : y ∈ interior (effDom ϕ))
    (hdiff : DifferentiableAt ℝ (fun z ↦ (ϕ z).toReal) y) :
    0 ≤ Optimization.erealBregmanDiv ϕ x y := by
  rw [Optimization.erealBregmanDiv_def]
  exact bregmanDivergence_nonneg_of_convexOn (isExtendedConvex_iff.1 hϕ).2 hx
    (interior_subset hy) hdiff

/-- Quadratic lower bound `D_ϕ(x, y) ≥ (θ / 2) * ‖x - y‖ ^ 2` on `(effDom ϕ) × interior (effDom ϕ)`
for an extended-real `θ`-strongly convex potential (eq. `(2.1)`). -/
theorem erealBregmanDiv_ge_half_theta_norm_sq {ϕ : H → EReal} {θ : ℝ} {x y : H}
    (hϕ : IsExtendedStrongConvex θ ϕ) (hx : x ∈ effDom ϕ) (hy : y ∈ interior (effDom ϕ))
    (hdiff : DifferentiableAt ℝ (fun z ↦ (ϕ z).toReal) y) :
    (θ / 2) * ‖x - y‖ ^ 2 ≤ Optimization.erealBregmanDiv ϕ x y := by
  rw [Optimization.erealBregmanDiv_def]
  exact bregmanDivergence_ge_half_theta_norm_sq (isExtendedStrongConvex_iff.1 hϕ).2.2 hx
    (interior_subset hy) hdiff

end Bregman

/-! ### Nonconvex Nonseparable Objective and Standing Assumptions 3.1 & 3.2 -/

section ObjectiveAndAssumptions

/-- Nonconvex, nonsmooth, nonseparable objective `L(x, y) = f(x) + Q(x, y) + g(y)` of Problem
`(1.1)`, evaluated on the $\ell_2$ Euclidean product space. -/
noncomputable def objectiveL {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) : EReal :=
  (f z.fst : EReal) + Q z + (g z.snd : EReal)

theorem objectiveL_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    objectiveL f Q g z = (f z.fst : EReal) + Q z + (g z.snd : EReal) := by
  rfl

@[simp, grind =]
theorem objectiveL_jointPair {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    objectiveL f Q g (jointPair x y) =
      (f x : EReal) + Q (jointPair x y) + (g y : EReal) := by
  rw [objectiveL_def, jointPair_fst, jointPair_snd]

/-- Real-valued trace `(L(z)).toReal` of `objectiveL f Q g`. -/
noncomputable def realObjectiveL {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) : ℝ :=
  (objectiveL f Q g z).toReal

theorem realObjectiveL_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    realObjectiveL f Q g z = (objectiveL f Q g z).toReal := by
  rfl

/-- When `Q` never takes `⊥`, `objectiveL f Q g` never takes `⊥`. -/
theorem objectiveL_ne_bot {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hQ : ∀ w, Q w ≠ ⊥)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    objectiveL f Q g z ≠ ⊥ := by
  rw [objectiveL_def]
  cases hQz : Q z with
  | bot => exact absurd hQz (hQ z)
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_bot _

/-- When `Q` never takes `⊥`, the effective domain of `objectiveL f Q g` equals `effDom Q`. -/
@[simp]
theorem effDom_objectiveL_eq {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hQ : ∀ w, Q w ≠ ⊥) :
    effDom (objectiveL f Q g) = effDom Q := by
  ext z
  rw [mem_effDom_iff, mem_effDom_iff, objectiveL_def]
  cases hQz : Q z with
  | bot => exact absurd hQz (hQ z)
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add]
    simp

/-- On `effDom Q` (when `∀ w, Q w ≠ ⊥`), `objectiveL` equals `((f x + Q(x,y).toReal + g y) : EReal)`
and `realObjectiveL` equals `f x + (Q(x,y)).toReal + g y`. -/
theorem objectiveL_eq_coe_of_mem_effDom {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hQ : ∀ w, Q w ≠ ⊥) (hz : z ∈ effDom Q) :
    objectiveL f Q g z = ((f z.fst + (Q z).toReal + g z.snd : ℝ) : EReal) := by
  conv_lhs => rw [objectiveL_def, ← coe_toReal_of_mem_effDom hQ hz]
  rw [← EReal.coe_add, ← EReal.coe_add]

theorem realObjectiveL_eq_of_mem_effDom {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hQ : ∀ w, Q w ≠ ⊥) (hz : z ∈ effDom Q) :
    realObjectiveL f Q g z = f z.fst + (Q z).toReal + g z.snd := by
  rw [realObjectiveL_def, objectiveL_eq_coe_of_mem_effDom hQ hz, EReal.toReal_coe]

/-- Partial limiting subdifferential `∂_x F(x, y)` with respect to the first block variable `x`. -/
noncomputable def partialSubdiffX {n m : ℕ}
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  VariationalAnalysis.innerLimitingSubdiff (fun u ↦ F (jointPair u y)) x

theorem partialSubdiffX_def {n m : ℕ}
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    partialSubdiffX F x y =
      VariationalAnalysis.innerLimitingSubdiff (fun u ↦ F (jointPair u y)) x := by
  rfl

@[simp, grind =]
theorem mem_partialSubdiffX_iff {n m : ℕ}
    {F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {x px : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    px ∈ partialSubdiffX F x y ↔
      px ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ F (jointPair u y)) x := by
  rfl

/-- Partial limiting subdifferential `∂_y F(x, y)` with respect to the second block variable `y`. -/
noncomputable def partialSubdiffY {n m : ℕ}
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  VariationalAnalysis.innerLimitingSubdiff (fun v ↦ F (jointPair x v)) y

theorem partialSubdiffY_def {n m : ℕ}
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    partialSubdiffY F x y =
      VariationalAnalysis.innerLimitingSubdiff (fun v ↦ F (jointPair x v)) y := by
  rfl

@[simp, grind =]
theorem mem_partialSubdiffY_iff {n m : ℕ}
    {F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} {y py : EuclideanSpace ℝ (Fin m)} :
    py ∈ partialSubdiffY F x y ↔
      py ∈ VariationalAnalysis.innerLimitingSubdiff (fun v ↦ F (jointPair x v)) y := by
  rfl

/-- Standing **Assumption 3.1** (`\label{Assumption31}`, eq. `(33.2)`):
- (i) `L` is lower bounded by a finite real constant;
- (ii) `f` and `g` are `C¹` with `Lf`- and `Lg`-Lipschitz gradients;
- (iii) `Q` is proper and lower semicontinuous;
- (iv) `ϕ₁` and `ϕ₂` are differentiable, `θ₁`- and `θ₂`-strongly convex with `θ₁ > Lf`,
  `θ₂ > Lg`, and have `η₁`- and `η₂`-Lipschitz gradients. -/
structure IsBregmanSplitting {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (Lf Lg θ₁ θ₂ η₁ η₂ : ℝ) : Prop where
  /-- (i) `L(x, y)` is bounded below on `ℝⁿ × ℝᵐ` by a finite real constant. -/
  exists_lower_bound : ∃ B : ℝ, ∀ z, (B : EReal) ≤ objectiveL f Q g z
  /-- (ii) `f` is continuously differentiable on `ℝⁿ`. -/
  contDiff_f : ContDiff ℝ 1 f
  /-- (ii) `g` is continuously differentiable on `ℝᵐ`. -/
  contDiff_g : ContDiff ℝ 1 g
  /-- Nonnegativity of the Lipschitz modulus `Lf`. -/
  nonneg_Lf : 0 ≤ Lf
  /-- Nonnegativity of the Lipschitz modulus `Lg`. -/
  nonneg_Lg : 0 ≤ Lg
  /-- (ii) `∇f` is `Lf`-Lipschitz continuous on `ℝⁿ`. -/
  lip_grad_f : ∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ Lf * ‖x₁ - x₂‖
  /-- (ii) `∇g` is `Lg`-Lipschitz continuous on `ℝᵐ`. -/
  lip_grad_g : ∀ y₁ y₂, ‖gradient g y₁ - gradient g y₂‖ ≤ Lg * ‖y₁ - y₂‖
  /-- (iii) `Q` is proper (`∀ z, Q z ≠ ⊥` and `effDom Q` nonempty). -/
  proper_Q : TauCeti.IsProper Q
  /-- (iii) `Q` is lower semicontinuous on `ℝⁿ × ℝᵐ`. -/
  lsc_Q : LowerSemicontinuous Q
  /-- (iv) `ϕ₁` is differentiable on `ℝⁿ`. -/
  diff_ϕ₁ : Differentiable ℝ ϕ₁
  /-- (iv) `ϕ₂` is differentiable on `ℝᵐ`. -/
  diff_ϕ₂ : Differentiable ℝ ϕ₂
  /-- (iv) `ϕ₁` is `θ₁`-strongly convex on `ℝⁿ`. -/
  strongConvex_ϕ₁ : StrongConvexOn Set.univ θ₁ ϕ₁
  /-- (iv) `ϕ₂` is `θ₂`-strongly convex on `ℝᵐ`. -/
  strongConvex_ϕ₂ : StrongConvexOn Set.univ θ₂ ϕ₂
  /-- (iv) `θ₁ > L_{∇f}`. -/
  lt_θ₁ : Lf < θ₁
  /-- (iv) `θ₂ > L_{∇g}`. -/
  lt_θ₂ : Lg < θ₂
  /-- Nonnegativity of the Lipschitz modulus `η₁`. -/
  nonneg_η₁ : 0 ≤ η₁
  /-- Nonnegativity of the Lipschitz modulus `η₂`. -/
  nonneg_η₂ : 0 ≤ η₂
  /-- (iv) `∇ϕ₁` is `η₁`-Lipschitz continuous. -/
  lip_grad_ϕ₁ : ∀ x₁ x₂, ‖gradient ϕ₁ x₁ - gradient ϕ₁ x₂‖ ≤ η₁ * ‖x₁ - x₂‖
  /-- (iv) `∇ϕ₂` is `η₂`-Lipschitz continuous. -/
  lip_grad_ϕ₂ : ∀ y₁ y₂, ‖gradient ϕ₂ y₁ - gradient ϕ₂ y₂‖ ≤ η₂ * ‖y₁ - y₂‖

/-- Sufficient-decrease constant `ρ = min((θ₁ - L_{∇f}) / 2, (θ₂ - L_{∇g}) / 2)` (`\label{lem31}`,
line 649). -/
noncomputable def descentModulus (Lf Lg θ₁ θ₂ : ℝ) : ℝ :=
  min ((θ₁ - Lf) / 2) ((θ₂ - Lg) / 2)

theorem descentModulus_def (Lf Lg θ₁ θ₂ : ℝ) :
    descentModulus Lf Lg θ₁ θ₂ = min ((θ₁ - Lf) / 2) ((θ₂ - Lg) / 2) := by
  rfl

/-- Under `IsBregmanSplitting`, `descentModulus Lf Lg θ₁ θ₂ > 0`. -/
theorem IsBregmanSplitting.descentModulus_pos {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (h : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) :
    0 < descentModulus Lf Lg θ₁ θ₂ := by
  rw [descentModulus_def, lt_min_iff]
  exact ⟨by linarith [h.lt_θ₁], by linarith [h.lt_θ₂]⟩

theorem IsBregmanSplitting.θ₁_pos {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (h : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) : 0 < θ₁ :=
  h.nonneg_Lf.trans_lt h.lt_θ₁

theorem IsBregmanSplitting.θ₂_pos {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (h : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) : 0 < θ₂ :=
  h.nonneg_Lg.trans_lt h.lt_θ₂

/-- Differentiable potentials with Lipschitz gradients are `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_one_of_differentiable_lip_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : E → ℝ} {η : ℝ}
    (hdiff : Differentiable ℝ ϕ) (hη : 0 ≤ η)
    (hlip : ∀ u v : E, ‖gradient ϕ u - gradient ϕ v‖ ≤ η * ‖u - v‖) :
    ContDiff ℝ 1 ϕ := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  have hfeq : fderiv ℝ ϕ = fun x ↦ (InnerProductSpace.toDual ℝ E) (gradient ϕ x) := by
    ext x v
    exact congrArg (· v) (hdiff x).hasGradientAt.hasFDerivAt.fderiv
  rw [hfeq]
  have hgrad_lip : LipschitzWith (Real.toNNReal η) (gradient ϕ) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal η hη]
      exact hlip u v
  exact (InnerProductSpace.toDual ℝ E).continuous.comp hgrad_lip.continuous

theorem IsBregmanSplitting.contDiff_ϕ₁ {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (h : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) :
    ContDiff ℝ 1 ϕ₁ :=
  contDiff_one_of_differentiable_lip_grad h.diff_ϕ₁ h.nonneg_η₁ h.lip_grad_ϕ₁

theorem IsBregmanSplitting.contDiff_ϕ₂ {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (h : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) :
    ContDiff ℝ 1 ϕ₂ :=
  contDiff_one_of_differentiable_lip_grad h.diff_ϕ₂ h.nonneg_η₂ h.lip_grad_ϕ₂

/-- Under `IsBregmanSplitting`, `objectiveL f Q g` is lower semicontinuous on `ℝⁿ × ℝᵐ`. -/
theorem IsBregmanSplitting.lowerSemicontinuous_objectiveL {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (h : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) :
    LowerSemicontinuous (objectiveL f Q g) := by
  have heq : objectiveL f Q g =
      fun z ↦ Q z + ((f z.fst + g z.snd : ℝ) : EReal) := by
    ext z
    rw [objectiveL_def, EReal.coe_add]
    ac_rfl
  rw [heq]
  have hcont : Continuous
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        ((f z.fst + g z.snd : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp ((h.contDiff_f.continuous.comp continuous_joint_fst).add
      (h.contDiff_g.continuous.comp continuous_joint_snd))
  exact h.lsc_Q.add' hcont.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- Standing **Assumption 3.2**:
- (i) `L` is coercive (`VariationalAnalysis.IsCoercive`) and `effDom Q` is closed;
- (ii) `∀ (x, y) ∈ effDom Q`, `∂_x Q(x, y) × ∂_y Q(x, y) ⊆ ∂Q(x, y)`;
- (iii) `Q(x, y) = q(x, y) + h(x)` where `h` is continuous on `effDom h`, `q` is continuous on
  `effDom Q`, `x ↦ q(x, y)` is `C¹` for every `y`, and `y ↦ ∇_x q(x, y)` is Lipschitz on bounded
  product subsets `D₁ × D₂ ⊆ effDom Q`. -/
structure IsRegularCoupledSplitting {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) : Prop where
  /-- (i) `L` is coercive on `ℝⁿ × ℝᵐ`. -/
  coercive_L : VariationalAnalysis.IsCoercive (objectiveL f Q g)
  /-- (i) `dom Q` is closed in `ℝⁿ × ℝᵐ`. -/
  isClosed_effDom_Q : IsClosed (effDom Q)
  /-- (ii) Partial subdifferentials obey `∂_x Q(x, y) × ∂_y Q(x, y) ⊆ ∂Q(x, y)` on `dom Q`. -/
  subdiff_prod_subset :
    ∀ x y, jointPair x y ∈ effDom Q →
      ∀ px ∈ partialSubdiffX Q x y, ∀ py ∈ partialSubdiffY Q x y,
        jointPair px py ∈ VariationalAnalysis.innerLimitingSubdiff Q (jointPair x y)
  /-- (iii) Decomposition `Q(x, y) = q(x, y) + h(x)` with smooth-in-`x` coupling `q` and locally
  Lipschitz partial gradient `y ↦ ∇_x q(x, y)` on bounded subsets `D₁ × D₂ ⊆ dom Q`. -/
  exists_decomposition :
    ∃ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
      (h : EuclideanSpace ℝ (Fin n) → EReal),
      (∀ x, h x ≠ ⊥) ∧
      (∀ x y, Q (jointPair x y) = (q x y : EReal) + h x) ∧
      ContinuousOn h (effDom h) ∧
      ContinuousOn (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        q z.fst z.snd) (effDom Q) ∧
      (∀ y, ContDiff ℝ 1 (fun x ↦ q x y)) ∧
      (∀ (D₁ : Set (EuclideanSpace ℝ (Fin n))) (D₂ : Set (EuclideanSpace ℝ (Fin m))),
        Bornology.IsBounded D₁ → Bornology.IsBounded D₂ →
        (∀ x ∈ D₁, ∀ y ∈ D₂, jointPair x y ∈ effDom Q) →
        ∃ ξ > (0 : ℝ), ∀ x ∈ D₁, ∀ y ∈ D₂, ∀ y' ∈ D₂,
          ‖gradient (fun u ↦ q u y) x - gradient (fun u ↦ q u y') x‖ ≤ ξ * ‖y - y'‖)

end ObjectiveAndAssumptions

end Papers.arxiv_2306_04208
