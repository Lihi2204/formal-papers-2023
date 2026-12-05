module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Homomorphically encrypted gradient descent algorithms for quadratic
   programming", arXiv:2309.01559, https://arxiv.org/abs/2309.01559. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Homomorphically Encrypted Gradient Descent for QP

Core mathematical definitions for the formalization of Bertolace, Gatsis, and Margellos,
*Homomorphically encrypted gradient descent algorithms for quadratic programming*
(`arXiv:2309.01559`), Sections II–IV (`main.tex`).

## Main definitions

- `qpObj`, `qpGrad`: unconstrained quadratic program objective `f(x) = (1/2) xᵀ Q x + pᵀ x` and
  linear gradient `∇ f(x) = Q x + p` (`main.tex:135-150`).
- `IsBetaSmooth`: Definition 2.1 (`main.tex:156-160`), `β`-smoothness of a continuously
  differentiable function `f` on a real Hilbert space, bridged to Mathlib's `LipschitzWith`.
- `IsAlphaStronglyConvex`: Definition 2.2 (`main.tex:162-167`), `α`-strong convexity via the
  first-order subgradient inequality, proved equivalent to Mathlib's `StrongConvexOn`.
- `gdIter`, `agdStep`, `agdIter`: plaintext Gradient Descent (bridged to
  `Cslib.MachineLearning.OnlineLearning.OCO.ogd`) and Nesterov's Accelerated Gradient Descent
  (`main.tex:147, 292-334`).
- `CyclotomicPolyRing`, `ckksRoot`, `ckksCanonicalEmbed`: polynomial ring `R[X] / (X^N + 1)` and
  CKKS canonical embedding at the `N` primitive `2N`-th roots of unity (`main.tex:190, 218-222`).
- `rotVec`, `SimdHEAlgebra`, `LeveledCipher`, `leveledSimd`, `rlweIdealSimd`: exact SIMD
  homomorphic encryption algebra (`⊕`, `⊖`, `•`, `⊙`, `Rot`, `Relinearize`) with both a
  depth-tracking leveled instance and an RLWE-pair `(c₁, c₂)` instance (`main.tex:275-280`).
- `rowMajorEncode`, `rowMajorDecode`, `rowMajorEquiv`, `replicateColVec`: row-major matrix
  encoding and column-replicated vector embedding into `d × d` matrices (`main.tex:358, 368-421`).
-/

public section

namespace Papers.arxiv_2309_01559

open scoped InnerProductSpace RealInnerProductSpace Polynomial
open Matrix

/-! ### Section II: Unconstrained Quadratic Programming, Smoothness, and Strong Convexity -/

section QPDefs

variable {ι : Type*} [Fintype ι]

/-- The unconstrained quadratic programming (QP) objective `f(x) = (1 / 2) * xᵀ Q x + pᵀ x` on
`EuclideanSpace ℝ ι` (`main.tex:135-138`). -/
noncomputable def qpObj (Q : Matrix ι ι ℝ) (p x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (Q *ᵥ x.ofLp)⟫ + ⟪p, x⟫

/-- The affine gradient map `x ↦ Q x + p` of the unconstrained QP for symmetric `Q`
(`main.tex:150`). -/
noncomputable def qpGrad (Q : Matrix ι ι ℝ) (p x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Q *ᵥ x.ofLp) + p

/-- Explicit formula for `qpObj`. -/
theorem qpObj_eq (Q : Matrix ι ι ℝ) (p x : EuclideanSpace ℝ ι) :
    qpObj Q p x = (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (Q *ᵥ x.ofLp)⟫ + ⟪p, x⟫ := by rfl

/-- Explicit formula for `qpGrad`. -/
theorem qpGrad_eq (Q : Matrix ι ι ℝ) (p x : EuclideanSpace ℝ ι) :
    qpGrad Q p x = WithLp.toLp 2 (Q *ᵥ x.ofLp) + p := by rfl

/-- Evaluation formula for `qpObj` in terms of `dotProduct`. -/
theorem qpObj_eq_dotProduct (Q : Matrix ι ι ℝ) (p x : EuclideanSpace ℝ ι) :
    qpObj Q p x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + (p.ofLp ⬝ᵥ x.ofLp) := by
  simp only [qpObj, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Evaluation of `qpObj` at `0`. -/
@[simp]
theorem qpObj_zero (Q : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) : qpObj Q p 0 = 0 := by
  simp [qpObj]

/-- Evaluation of `qpGrad` at `0`. -/
@[simp]
theorem qpGrad_zero (Q : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) : qpGrad Q p 0 = p := by
  simp [qpGrad]

/-- Difference of `qpGrad` at two points `x` and `y`: `(Q x + p) - (Q y + p) = Q (x - y)`. -/
theorem qpGrad_sub (Q : Matrix ι ι ℝ) (p x y : EuclideanSpace ℝ ι) :
    qpGrad Q p x - qpGrad Q p y = WithLp.toLp 2 (Q *ᵥ (x - y).ofLp) := by
  ext i
  simp [qpGrad, mulVec_sub]

/-- Second-order Taylor expansion of `qpObj` for symmetric `Q`:
`f(y) = f(x) + ⟪Q x + p, y - x⟫ + (1 / 2) * (y - x)ᵀ Q (y - x)`. -/
theorem qpObj_taylor {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (p x y : EuclideanSpace ℝ ι) :
    qpObj Q p y = qpObj Q p x + ⟪qpGrad Q p x, y - x⟫ +
      (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (Q *ᵥ (y - x).ofLp)) := by
  rw [qpObj_eq_dotProduct, qpObj_eq_dotProduct]
  have hinner : ⟪qpGrad Q p x, y - x⟫ =
      (y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) + (y.ofLp - x.ofLp) ⬝ᵥ p.ofLp := by
    simp only [qpGrad, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_add,
      WithLp.ofLp_sub, dotProduct_add]
  have hsym : x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
  rw [hinner, WithLp.ofLp_sub, mulVec_sub]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm p.ofLp y.ofLp,
    dotProduct_comm p.ofLp x.ofLp, hsym]
  ring

end QPDefs

section SmoothAndStronglyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Definition 2.1** (`main.tex:156-160`): A continuously differentiable function `f : E → ℝ` is
`β`-smooth if its gradient `∇ f` is `β`-Lipschitz, i.e.,
`‖∇ f(x) - ∇ f(y)‖ ≤ β * ‖x - y‖` for all `x, y : E`. -/
def IsBetaSmooth (β : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖

/-- **Definition 2.2** (`main.tex:162-167`): A differentiable function `f : E → ℝ` is
`α`-strongly convex, with `α > 0`, if for all `x, y : E`,
`f x - f y ≤ ⟪∇ f x, x - y⟫ - (α / 2) * ‖x - y‖ ^ 2`. -/
def IsAlphaStronglyConvex (α : ℝ) (f : E → ℝ) : Prop :=
  0 < α ∧ Differentiable ℝ f ∧
    ∀ x y : E, f x - f y ≤ ⟪gradient f x, x - y⟫ - (α / 2) * ‖x - y‖ ^ 2

/-- Characterization of `IsBetaSmooth` by `ContDiff ℝ 1` and Lipschitz gradient. -/
theorem isBetaSmooth_iff {β : ℝ} {f : E → ℝ} :
    IsBetaSmooth β f ↔ ContDiff ℝ 1 f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖ :=
  Iff.rfl

/-- Extract `ContDiff ℝ 1` from `IsBetaSmooth`. -/
theorem IsBetaSmooth.contDiff {β : ℝ} {f : E → ℝ} (hf : IsBetaSmooth β f) : ContDiff ℝ 1 f :=
  hf.1

/-- Extract the gradient Lipschitz bound from `IsBetaSmooth`. -/
theorem IsBetaSmooth.lipschitz_grad {β : ℝ} {f : E → ℝ} (hf : IsBetaSmooth β f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖ :=
  hf.2 x y

/-- Characterization of `IsAlphaStronglyConvex` (Definition 2.2). -/
theorem isAlphaStronglyConvex_iff {α : ℝ} {f : E → ℝ} :
    IsAlphaStronglyConvex α f ↔
      0 < α ∧ Differentiable ℝ f ∧
        ∀ x y : E, f x - f y ≤ ⟪gradient f x, x - y⟫ - (α / 2) * ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Extract positivity `0 < α` from `IsAlphaStronglyConvex`. -/
theorem IsAlphaStronglyConvex.pos {α : ℝ} {f : E → ℝ} (hf : IsAlphaStronglyConvex α f) : 0 < α :=
  hf.1

/-- Extract differentiability from `IsAlphaStronglyConvex`. -/
theorem IsAlphaStronglyConvex.differentiable {α : ℝ} {f : E → ℝ} (hf : IsAlphaStronglyConvex α f) :
    Differentiable ℝ f :=
  hf.2.1

/-- Extract the subgradient strong-convexity inequality from `IsAlphaStronglyConvex`. -/
theorem IsAlphaStronglyConvex.subgrad_le {α : ℝ} {f : E → ℝ} (hf : IsAlphaStronglyConvex α f)
    (x y : E) :
    f x - f y ≤ ⟪gradient f x, x - y⟫ - (α / 2) * ‖x - y‖ ^ 2 :=
  hf.2.2 x y

/-- Characterization of `IsBetaSmooth` via Mathlib's `LipschitzWith` for `β : NNReal`. -/
theorem isBetaSmooth_iff_lipschitzWith {β : NNReal} {f : E → ℝ} :
    IsBetaSmooth (β : ℝ) f ↔ ContDiff ℝ 1 f ∧ LipschitzWith β (gradient f) := by
  constructor
  · rintro ⟨hC1, hlip⟩
    refine ⟨hC1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa only [dist_eq_norm, NNReal.coe_mk] using hlip x y
  · rintro ⟨hC1, hlip⟩
    refine ⟨hC1, fun x y ↦ ?_⟩
    simpa only [dist_eq_norm] using hlip.dist_le_mul x y

/-- Every `β`-smooth function is differentiable everywhere. -/
theorem IsBetaSmooth.differentiable {β : ℝ} {f : E → ℝ} (hf : IsBetaSmooth β f) :
    Differentiable ℝ f :=
  hf.1.differentiable one_ne_zero

/-- Fundamental quadratic upper bound (descent lemma) for `β`-smooth functions (`β ≥ 0`), proved
via `CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv`. -/
theorem IsBetaSmooth.quad_upper_bound {β : ℝ} {f : E → ℝ} (hf : IsBetaSmooth β f) (hβ : 0 ≤ β)
    (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (β / 2) * ‖y - x‖ ^ 2 := by
  let βnn : NNReal := ⟨β, hβ⟩
  have hf' : IsBetaSmooth (βnn : ℝ) f := hf
  have hlipGrad : LipschitzWith βnn (gradient f) :=
    (isBetaSmooth_iff_lipschitzWith.mp hf').2
  have htoDual : LipschitzWith 1 (InnerProductSpace.toDual ℝ E) :=
    (InnerProductSpace.toDual ℝ E).lipschitzWith
  have hlipF : LipschitzWith βnn (fun z ↦ InnerProductSpace.toDual ℝ E (gradient f z)) := by
    have hcomp := htoDual.comp hlipGrad
    rwa [one_mul] at hcomp
  have hderiv : ∀ z, HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f z)) z := fun z ↦
    (hf.differentiable z).hasGradientAt.hasFDerivAt
  have hbound := image_le_of_lipschitzWith_hasFDerivAt hderiv hlipF x y
  have hβcoe : (βnn : ℝ) = β := rfl
  rw [hβcoe] at hbound
  simpa only [InnerProductSpace.toDual_apply_apply] using hbound

/-- Equivalence between Definition 2.2 (`IsAlphaStronglyConvex`) and Mathlib's `StrongConvexOn`
for differentiable functions with `α > 0`, reusing
`CslibFrontier.Foundations.Analysis.Convex.FirstOrder`. -/
theorem isAlphaStronglyConvex_iff_strongConvexOn {α : ℝ} {f : E → ℝ} :
    IsAlphaStronglyConvex α f ↔ 0 < α ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ α f := by
  constructor
  · rintro ⟨hα, hdiff, hsub⟩
    refine ⟨hα, hdiff, strongConvexOn_iff_convex.mpr ?_⟩
    refine convexOn_of_forall_add_inner_le convex_univ (g := fun x ↦ gradient f x - α • x) ?_
    intro x _ y _
    have hxy := hsub x y
    have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hinner : ⟪gradient f x - α • x, y - x⟫ =
        -⟪gradient f x, x - y⟫ - α * ⟪x, y⟫ + α * ‖x‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    rw [hnorm] at hxy
    rw [hinner]
    linarith
  · rintro ⟨hα, hdiff, hsc⟩
    refine ⟨hα, hdiff, fun x y ↦ ?_⟩
    have h := hsc.add_inner_add_le_of_hasGradientAt (Set.mem_univ x) (Set.mem_univ y)
      (hdiff x).hasGradientAt
    have hneg : ⟪gradient f x, y - x⟫ = -⟪gradient f x, x - y⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    rw [hneg, hnorm] at h
    linarith

/-- If `f` is `α`-strongly convex and `β`-smooth on a nontrivial space, then `α ≤ β`. -/
theorem IsAlphaStronglyConvex.le_beta_of_isBetaSmooth [Nontrivial E] {α β : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (hsm : IsBetaSmooth β f) : α ≤ β := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have h1 := hsc.2.2 x y
  have h2 := hsc.2.2 y x
  have hinner_add : ⟪gradient f x, x - y⟫ + ⟪gradient f y, y - x⟫ =
      ⟪gradient f x - gradient f y, x - y⟫ := by
    rw [← neg_sub x y, inner_neg_right, inner_sub_left]
    ring
  have hnorm_sym : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hlower : α * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := by
    rw [hnorm_sym] at h2
    linarith
  have hcs : ⟪gradient f x - gradient f y, x - y⟫ ≤ ‖gradient f x - gradient f y‖ * ‖x - y‖ :=
    real_inner_le_norm _ _
  have hlip : ‖gradient f x - gradient f y‖ * ‖x - y‖ ≤ β * ‖x - y‖ ^ 2 := by
    calc ‖gradient f x - gradient f y‖ * ‖x - y‖
        ≤ (β * ‖x - y‖) * ‖x - y‖ := mul_le_mul_of_nonneg_right (hsm.2 x y) (norm_nonneg _)
      _ = β * ‖x - y‖ ^ 2 := by ring
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  nlinarith

/-- For an `α`-strongly convex function `f`, any stationary point `∇ f(x*) = 0` is a global
minimizer satisfying the quadratic growth bound `f(x) - f(x*) ≥ (α / 2) * ‖x - x*‖ ^ 2`. -/
theorem IsAlphaStronglyConvex.quad_growth_of_grad_eq_zero {α : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) {xStar : E} (hgrad : gradient f xStar = 0) (x : E) :
    (α / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have h := hsc.2.2 xStar x
  rw [hgrad, inner_zero_left, norm_sub_rev xStar x] at h
  linarith

/-- For a `β`-smooth function `f` (`β ≥ 0`), any stationary point `∇ f(x*) = 0` satisfies the
quadratic upper bound `f(x) - f(x*) ≤ (β / 2) * ‖x - x*‖ ^ 2`. -/
theorem IsBetaSmooth.sub_le_of_grad_eq_zero {β : ℝ} {f : E → ℝ}
    (hsm : IsBetaSmooth β f) (hβ : 0 ≤ β) {xStar : E} (hgrad : gradient f xStar = 0) (x : E) :
    f x - f xStar ≤ (β / 2) * ‖x - xStar‖ ^ 2 := by
  have h := hsm.quad_upper_bound hβ xStar x
  rw [hgrad, inner_zero_left] at h
  linarith

end SmoothAndStronglyConvex

/-! ### Plaintext Gradient Descent and Accelerated Gradient Descent Iterates -/

section PlaintextDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient Descent (GD) iteration `x_{t+1} = x_t - η • ∇ f(x_t)` (`main.tex:147`). -/
noncomputable def gdIter (f : E → ℝ) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => gdIter f η x₀ t - η • gradient f (gdIter f η x₀ t)

@[simp]
theorem gdIter_zero (f : E → ℝ) (η : ℝ) (x₀ : E) : gdIter f η x₀ 0 = x₀ := by rfl

@[simp]
theorem gdIter_succ (f : E → ℝ) (η : ℝ) (x₀ : E) (t : ℕ) :
    gdIter f η x₀ (t + 1) = gdIter f η x₀ t - η • gradient f (gdIter f η x₀ t) := by rfl

/-- Exact bridge showing `gdIter` coincides with `Cslib.MachineLearning.OnlineLearning.OCO.ogd`
specialized to unconstrained projection `id`, constant step-size `η`, and stationary gradient
`∇ f`. -/
theorem gdIter_eq_ogd (f : E → ℝ) (η : ℝ) (x₀ : E) (t : ℕ) :
    gdIter f η x₀ t =
      Cslib.MachineLearning.OnlineLearning.OCO.ogd id (fun _ ↦ η) (fun _ ↦ gradient f) x₀ t := by
  induction t with
  | zero =>
    rw [gdIter_zero, Cslib.MachineLearning.OnlineLearning.OCO.ogd_zero]
  | succ t ih =>
    rw [gdIter_succ, Cslib.MachineLearning.OnlineLearning.OCO.ogd_succ, ih, id_eq]

/-- Momentum parameter `γ = (√κ - 1) / (√κ + 1)` used in Nesterov's Accelerated Gradient Descent
(Algorithm 1, `main.tex:303`), where `κ = β / α`. -/
noncomputable def agdMomentum (α β : ℝ) : ℝ :=
  (Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)

/-- Explicit formula for `agdMomentum`. -/
theorem agdMomentum_eq (α β : ℝ) :
    agdMomentum α β = (Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1) := by rfl

/-- One step of Nesterov's constant-step Accelerated Gradient Descent (Algorithm 1 in plaintext,
`main.tex:302-306`), updating `(x_-, y_-) ↦ (x_+, y_+)` with `y_+ = x_- - (1 / β) • ∇ f(x_-)` and
`x_+ = (1 + γ) • y_+ - γ • y_-`. -/
noncomputable def agdStep (f : E → ℝ) (α β : ℝ) (state : E × E) : E × E :=
  let yNext := state.1 - (1 / β) • gradient f state.1
  let γ := agdMomentum α β
  let xNext := (1 + γ) • yNext - γ • state.2
  (xNext, yNext)

/-- `t` iterations of plaintext Nesterov Accelerated Gradient Descent starting from `(x₀, x₀)`
(`main.tex:298-308`), returning `(x_t, y_t)`. -/
noncomputable def agdIter (f : E → ℝ) (α β : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 => agdStep f α β (agdIter f α β x₀ t)

@[simp]
theorem agdIter_zero (f : E → ℝ) (α β : ℝ) (x₀ : E) : agdIter f α β x₀ 0 = (x₀, x₀) := by rfl

@[simp]
theorem agdIter_succ (f : E → ℝ) (α β : ℝ) (x₀ : E) (t : ℕ) :
    agdIter f α β x₀ (t + 1) = agdStep f α β (agdIter f α β x₀ t) := by rfl

/-- Explicit `y`-update formula for `agdIter`: `y_{t+1} = x_t - (1 / β) • ∇ f(x_t)`. -/
theorem agdIter_snd_succ (f : E → ℝ) (α β : ℝ) (x₀ : E) (t : ℕ) :
    (agdIter f α β x₀ (t + 1)).2 =
      (agdIter f α β x₀ t).1 - (1 / β) • gradient f (agdIter f α β x₀ t).1 := by rfl

/-- Explicit `x`-update formula for `agdIter`:
`x_{t+1} = (1 + γ) • y_{t+1} - γ • y_t`. -/
theorem agdIter_fst_succ (f : E → ℝ) (α β : ℝ) (x₀ : E) (t : ℕ) :
    (agdIter f α β x₀ (t + 1)).1 =
      (1 + agdMomentum α β) • (agdIter f α β x₀ (t + 1)).2 -
        agdMomentum α β • (agdIter f α β x₀ t).2 := by rfl

end PlaintextDescent

/-! ### Section III-A: Cyclotomic Polynomial Rings and CKKS Canonical Embedding -/

section CyclotomicRings

/-- The negacyclic polynomial ring `R[X] / (X^N + 1)` underlying BFV, BGV, and CKKS
(`main.tex:190, 218-222`). -/
abbrev CyclotomicPolyRing (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  R[X] ⧸ Ideal.span ({Polynomial.X ^ N + 1} : Set R[X])

/-- The `j`-th primitive `2N`-th root of unity `ζ_j = exp(i π (2 j + 1) / N)` used in the CKKS
canonical embedding `σ : R[ℂ] → ℂ^N` (`main.tex:222`). -/
noncomputable def ckksRoot (N : ℕ) (j : Fin N) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((2 * (j.1 : ℂ) + 1) / (N : ℂ)))

/-- Every `ckksRoot N j` is a root of `X^N + 1`, i.e., `(ckksRoot N j) ^ N = -1`. -/
theorem ckksRoot_pow_eq_neg_one {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (ckksRoot N j) ^ N = -1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ckksRoot, ← Complex.exp_nat_mul]
  have hexp : (N : ℂ) * (Complex.I * Real.pi * ((2 * (j.1 : ℂ) + 1) / (N : ℂ))) =
      ((2 * j.1 : ℕ) : ℂ) * (Real.pi * Complex.I) + Real.pi * Complex.I := by
    push_cast
    field_simp [hN0]
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  have h2pi : ((2 * j.1 : ℕ) : ℂ) * (Real.pi * Complex.I) =
      (j.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h2pi, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

/-- Every `ckksRoot N j` lies on the unit circle (`‖ckksRoot N j‖ = 1`), matching footnote 2
(`main.tex:222`). -/
theorem norm_ckksRoot (N : ℕ) (j : Fin N) : ‖ckksRoot N j‖ = 1 := by
  rw [ckksRoot]
  have harg : Complex.I * Real.pi * ((2 * (j.1 : ℂ) + 1) / (N : ℂ)) =
      (((Real.pi * ((2 * (j.1 : ℝ) + 1) / (N : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate pairing of the `N` roots of `X^N + 1`: `star (ckksRoot N j) = ckksRoot N j.rev`
(`main.tex:222`, footnote 2 explaining why the real/complex slot capacity is `N / 2`). -/
theorem ckksRoot_conj_rev {N : ℕ} (hN : 0 < N) (j : Fin N) :
    star (ckksRoot N j) = ckksRoot N j.rev := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ckksRoot, ckksRoot, Complex.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (Complex.I * Real.pi * ((2 * (j.1 : ℂ) + 1) / (N : ℂ))) =
      -(Complex.I * Real.pi * ((2 * (j.1 : ℂ) + 1) / (N : ℂ))) := by
    simp only [map_mul, map_div₀, map_add, map_one, map_ofNat, map_natCast, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rw [hconj]
  have hrev : (j.rev.1 : ℂ) = (N : ℂ) - 1 - (j.1 : ℂ) := by
    have hj : j.1 + 1 ≤ N := j.2
    have hval : j.rev.1 = N - (j.1 + 1) := rfl
    rw [hval, Nat.cast_sub hj]
    push_cast
    ring
  have hdiff : Complex.I * Real.pi * ((2 * (j.rev.1 : ℂ) + 1) / (N : ℂ)) =
      -(Complex.I * Real.pi * ((2 * (j.1 : ℂ) + 1) / (N : ℂ))) + 2 * Real.pi * Complex.I := by
    rw [hrev]
    field_simp [hN0]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The CKKS canonical embedding `σ : ℂ[X] / (X^N + 1) →+* (Fin N → ℂ)` evaluating a polynomial
coset at the `N` primitive `2N`-th roots of unity `ckksRoot N j` (`main.tex:222`). -/
noncomputable def ckksCanonicalEmbed (N : ℕ) (hN : 0 < N) :
    CyclotomicPolyRing ℂ N →+* (Fin N → ℂ) :=
  Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ N + 1} : Set ℂ[X]))
    (RingHom.pi fun j ↦ Polynomial.evalRingHom (ckksRoot N j)) <| by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      ext j
      simp [RingHom.pi_apply, ckksRoot_pow_eq_neg_one hN j]

/-- Evaluation formula for `ckksCanonicalEmbed` on a quotient coset `Ideal.Quotient.mk _ p`. -/
@[simp]
theorem ckksCanonicalEmbed_mk (N : ℕ) (hN : 0 < N) (p : ℂ[X]) (j : Fin N) :
    ckksCanonicalEmbed N hN (Ideal.Quotient.mk _ p) j = p.eval (ckksRoot N j) := by
  rfl

end CyclotomicRings

/-! ### Section IV: SIMD Homomorphic Encryption Algebra, Depth Tracking, and Matrix Encoding -/

section SimdHE

/-- Cyclic left rotation of an `m`-slot vector by `l` positions:
`(rotVec l v)_r = v_{(r + l) mod m}` (Algorithm 3, `main.tex:350`). -/
def rotVec {R : Type*} {m : ℕ} (l : ℕ) (v : Fin m → R) : Fin m → R :=
  fun r ↦ v ⟨(r.1 + l) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩

/-- Evaluation formula for `rotVec`. -/
theorem rotVec_apply {R : Type*} {m : ℕ} (l : ℕ) (v : Fin m → R) (r : Fin m) :
    rotVec l v r = v ⟨(r.1 + l) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩ := by
  rfl

@[simp]
theorem rotVec_zero {R : Type*} {m : ℕ} (v : Fin m → R) : rotVec 0 v = v := by
  ext r
  simp [rotVec, Nat.mod_eq_of_lt r.2]

theorem rotVec_add {R : Type*} {m : ℕ} (l₁ l₂ : ℕ) (v : Fin m → R) :
    rotVec l₁ (rotVec l₂ v) = rotVec (l₁ + l₂) v := by
  ext r
  simp only [rotVec]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Algebraic interface for exact SIMD homomorphic encryption over `m`-slot plaintext vectors
`Fin m → R`, modeling the paper's operations `⊕` (`add`), `⊖` (`sub`), `•` (`mul`), `⊙` (`pmul`),
`Rot` (`rot`), and `Relinearize` (`relin`) (`main.tex:275-280, 342-421`). -/
structure SimdHEAlgebra (R : Type*) [CommRing R] (m : ℕ) (C : Type*) where
  /-- Decryption map from ciphertexts to `m`-slot plaintext vectors. -/
  dec : C → (Fin m → R)
  /-- Fresh encryption of the zero vector (`CipherText()`). -/
  zero : C
  /-- Ciphertext-ciphertext addition (`⊕`). -/
  add : C → C → C
  /-- Ciphertext-ciphertext subtraction (`⊖`). -/
  sub : C → C → C
  /-- Ciphertext-ciphertext slotwise multiplication (`•`). -/
  mul : C → C → C
  /-- Plaintext-ciphertext slotwise multiplication (`⊙`). -/
  pmul : (Fin m → R) → C → C
  /-- Cyclic left slot rotation (`Rot(c, l)`). -/
  rot : C → ℕ → C
  /-- Ciphertext relinearization (`Relinearize(c)`). -/
  relin : C → C
  /-- Decryption of `zero` is `0`. -/
  dec_zero : dec zero = 0
  /-- Homomorphic addition law. -/
  dec_add : ∀ c₁ c₂, dec (add c₁ c₂) = dec c₁ + dec c₂
  /-- Homomorphic subtraction law. -/
  dec_sub : ∀ c₁ c₂, dec (sub c₁ c₂) = dec c₁ - dec c₂
  /-- Homomorphic ciphertext-ciphertext multiplication law. -/
  dec_mul : ∀ c₁ c₂, dec (mul c₁ c₂) = dec c₁ * dec c₂
  /-- Homomorphic plaintext-ciphertext multiplication law. -/
  dec_pmul : ∀ u c, dec (pmul u c) = u * dec c
  /-- Homomorphic rotation law. -/
  dec_rot : ∀ c l, dec (rot c l) = rotVec l (dec c)
  /-- Relinearization preserves decrypted plaintexts. -/
  dec_relin : ∀ c, dec (relin c) = dec c

/-- Concrete leveled SIMD ciphertext tracking both the exact `m`-slot plaintext value and the
circuit's multiplicative and relinearization depth metrics (`main.tex:391-403, 430`). -/
@[ext]
structure LeveledCipher (R : Type*) (m : ℕ) where
  /-- Exact `m`-slot plaintext vector represented by the ciphertext. -/
  val : Fin m → R
  /-- Ciphertext-ciphertext (`•`) multiplicative depth. -/
  ccMulDepth : ℕ
  /-- Plaintext-ciphertext (`⊙`) multiplicative depth. -/
  pcMulDepth : ℕ
  /-- Total multiplicative depth (each `•` and each `⊙` increments depth by `1`). -/
  mulDepth : ℕ
  /-- Relinearization depth (each `Relinearize` increments depth by `1`). -/
  relinDepth : ℕ

/-- Construct a fresh (depth-`0`) `LeveledCipher` encrypting a plaintext vector `v`. -/
def LeveledCipher.fresh {R : Type*} {m : ℕ} (v : Fin m → R) : LeveledCipher R m where
  val := v
  ccMulDepth := 0
  pcMulDepth := 0
  mulDepth := 0
  relinDepth := 0

@[simp]
theorem LeveledCipher.fresh_val {R : Type*} {m : ℕ} (v : Fin m → R) :
    (LeveledCipher.fresh v).val = v := by rfl

@[simp]
theorem LeveledCipher.fresh_ccMulDepth {R : Type*} {m : ℕ} (v : Fin m → R) :
    (LeveledCipher.fresh v).ccMulDepth = 0 := by rfl

@[simp]
theorem LeveledCipher.fresh_pcMulDepth {R : Type*} {m : ℕ} (v : Fin m → R) :
    (LeveledCipher.fresh v).pcMulDepth = 0 := by rfl

@[simp]
theorem LeveledCipher.fresh_mulDepth {R : Type*} {m : ℕ} (v : Fin m → R) :
    (LeveledCipher.fresh v).mulDepth = 0 := by rfl

@[simp]
theorem LeveledCipher.fresh_relinDepth {R : Type*} {m : ℕ} (v : Fin m → R) :
    (LeveledCipher.fresh v).relinDepth = 0 := by rfl

/-- Canonical depth-tracking `SimdHEAlgebra` on `LeveledCipher R m`. -/
def leveledSimd (R : Type*) [CommRing R] (m : ℕ) : SimdHEAlgebra R m (LeveledCipher R m) where
  dec := LeveledCipher.val
  zero := LeveledCipher.fresh 0
  add c₁ c₂ :=
    { val := c₁.val + c₂.val
      ccMulDepth := max c₁.ccMulDepth c₂.ccMulDepth
      pcMulDepth := max c₁.pcMulDepth c₂.pcMulDepth
      mulDepth := max c₁.mulDepth c₂.mulDepth
      relinDepth := max c₁.relinDepth c₂.relinDepth }
  sub c₁ c₂ :=
    { val := c₁.val - c₂.val
      ccMulDepth := max c₁.ccMulDepth c₂.ccMulDepth
      pcMulDepth := max c₁.pcMulDepth c₂.pcMulDepth
      mulDepth := max c₁.mulDepth c₂.mulDepth
      relinDepth := max c₁.relinDepth c₂.relinDepth }
  mul c₁ c₂ :=
    { val := c₁.val * c₂.val
      ccMulDepth := max c₁.ccMulDepth c₂.ccMulDepth + 1
      pcMulDepth := max c₁.pcMulDepth c₂.pcMulDepth
      mulDepth := max c₁.mulDepth c₂.mulDepth + 1
      relinDepth := max c₁.relinDepth c₂.relinDepth }
  pmul u c :=
    { val := u * c.val
      ccMulDepth := c.ccMulDepth
      pcMulDepth := c.pcMulDepth + 1
      mulDepth := c.mulDepth + 1
      relinDepth := c.relinDepth }
  rot c l :=
    { val := rotVec l c.val
      ccMulDepth := c.ccMulDepth
      pcMulDepth := c.pcMulDepth
      mulDepth := c.mulDepth
      relinDepth := c.relinDepth }
  relin c :=
    { val := c.val
      ccMulDepth := c.ccMulDepth
      pcMulDepth := c.pcMulDepth
      mulDepth := c.mulDepth
      relinDepth := c.relinDepth + 1 }
  dec_zero := rfl
  dec_add _ _ := rfl
  dec_sub _ _ := rfl
  dec_mul _ _ := rfl
  dec_pmul _ _ := rfl
  dec_rot _ _ := rfl
  dec_relin _ := rfl

@[simp]
theorem leveledSimd_dec {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m) :
    (leveledSimd R m).dec c = c.val := by rfl

@[simp]
theorem leveledSimd_zero {R : Type*} [CommRing R] {m : ℕ} :
    (leveledSimd R m).zero = LeveledCipher.fresh 0 := by rfl

@[simp]
theorem leveledSimd_add_val {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).add c₁ c₂).val = c₁.val + c₂.val := by rfl

@[simp]
theorem leveledSimd_add_ccMulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).add c₁ c₂).ccMulDepth = max c₁.ccMulDepth c₂.ccMulDepth := by rfl

@[simp]
theorem leveledSimd_add_pcMulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).add c₁ c₂).pcMulDepth = max c₁.pcMulDepth c₂.pcMulDepth := by rfl

@[simp]
theorem leveledSimd_add_mulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).add c₁ c₂).mulDepth = max c₁.mulDepth c₂.mulDepth := by rfl

@[simp]
theorem leveledSimd_add_relinDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).add c₁ c₂).relinDepth = max c₁.relinDepth c₂.relinDepth := by rfl

@[simp]
theorem leveledSimd_sub_ccMulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).sub c₁ c₂).ccMulDepth = max c₁.ccMulDepth c₂.ccMulDepth := by rfl

@[simp]
theorem leveledSimd_sub_pcMulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).sub c₁ c₂).pcMulDepth = max c₁.pcMulDepth c₂.pcMulDepth := by rfl

@[simp]
theorem leveledSimd_sub_mulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).sub c₁ c₂).mulDepth = max c₁.mulDepth c₂.mulDepth := by rfl

@[simp]
theorem leveledSimd_sub_relinDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).sub c₁ c₂).relinDepth = max c₁.relinDepth c₂.relinDepth := by rfl

@[simp]
theorem leveledSimd_mul_ccMulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).mul c₁ c₂).ccMulDepth = max c₁.ccMulDepth c₂.ccMulDepth + 1 := by rfl

@[simp]
theorem leveledSimd_mul_pcMulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).mul c₁ c₂).pcMulDepth = max c₁.pcMulDepth c₂.pcMulDepth := by rfl

@[simp]
theorem leveledSimd_mul_mulDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).mul c₁ c₂).mulDepth = max c₁.mulDepth c₂.mulDepth + 1 := by rfl

@[simp]
theorem leveledSimd_mul_relinDepth {R : Type*} [CommRing R] {m : ℕ} (c₁ c₂ : LeveledCipher R m) :
    ((leveledSimd R m).mul c₁ c₂).relinDepth = max c₁.relinDepth c₂.relinDepth := by rfl

@[simp]
theorem leveledSimd_pmul_ccMulDepth {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R)
    (c : LeveledCipher R m) :
    ((leveledSimd R m).pmul u c).ccMulDepth = c.ccMulDepth := by rfl

@[simp]
theorem leveledSimd_pmul_pcMulDepth {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R)
    (c : LeveledCipher R m) :
    ((leveledSimd R m).pmul u c).pcMulDepth = c.pcMulDepth + 1 := by rfl

@[simp]
theorem leveledSimd_pmul_mulDepth {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R)
    (c : LeveledCipher R m) :
    ((leveledSimd R m).pmul u c).mulDepth = c.mulDepth + 1 := by rfl

@[simp]
theorem leveledSimd_pmul_relinDepth {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R)
    (c : LeveledCipher R m) :
    ((leveledSimd R m).pmul u c).relinDepth = c.relinDepth := by rfl

@[simp]
theorem leveledSimd_rot_ccMulDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m)
    (l : ℕ) :
    ((leveledSimd R m).rot c l).ccMulDepth = c.ccMulDepth := by rfl

@[simp]
theorem leveledSimd_rot_pcMulDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m)
    (l : ℕ) :
    ((leveledSimd R m).rot c l).pcMulDepth = c.pcMulDepth := by rfl

@[simp]
theorem leveledSimd_rot_mulDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m)
    (l : ℕ) :
    ((leveledSimd R m).rot c l).mulDepth = c.mulDepth := by rfl

@[simp]
theorem leveledSimd_rot_relinDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m)
    (l : ℕ) :
    ((leveledSimd R m).rot c l).relinDepth = c.relinDepth := by rfl

@[simp]
theorem leveledSimd_relin_ccMulDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m) :
    ((leveledSimd R m).relin c).ccMulDepth = c.ccMulDepth := by rfl

@[simp]
theorem leveledSimd_relin_pcMulDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m) :
    ((leveledSimd R m).relin c).pcMulDepth = c.pcMulDepth := by rfl

@[simp]
theorem leveledSimd_relin_mulDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m) :
    ((leveledSimd R m).relin c).mulDepth = c.mulDepth := by rfl

@[simp]
theorem leveledSimd_relin_relinDepth {R : Type*} [CommRing R] {m : ℕ} (c : LeveledCipher R m) :
    ((leveledSimd R m).relin c).relinDepth = c.relinDepth + 1 := by rfl

/-- Exact two-component RLWE-style ciphertext `(c₁, c₂)` with decryption `c₁ + c₂ * sk` in the
noiseless algebraic model (`main.tex:190, 213`), where `sk : Fin m → R` is a slot-invariant
secret key (`fun _ ↦ s`). -/
def rlweIdealSimd (R : Type*) [CommRing R] (m : ℕ) (s : R) :
    SimdHEAlgebra R m ((Fin m → R) × (Fin m → R)) where
  dec c := c.1 + c.2 * fun _ ↦ s
  zero := (0, 0)
  add c₁ c₂ := (c₁.1 + c₂.1, c₁.2 + c₂.2)
  sub c₁ c₂ := (c₁.1 - c₂.1, c₁.2 - c₂.2)
  mul c₁ c₂ :=
    (c₁.1 * c₂.1 + (c₁.2 * c₂.2) * (fun _ ↦ s * s), c₁.1 * c₂.2 + c₁.2 * c₂.1)
  pmul u c := (u * c.1, u * c.2)
  rot c l := (rotVec l c.1, rotVec l c.2)
  relin c := c
  dec_zero := by simp
  dec_add c₁ c₂ := by ext r; simp; ring
  dec_sub c₁ c₂ := by ext r; simp; ring
  dec_mul c₁ c₂ := by ext r; simp; ring
  dec_pmul u c := by ext r; simp; ring
  dec_rot c l := by ext r; simp [rotVec]
  dec_relin _ := rfl

@[simp]
theorem rlweIdealSimd_dec {R : Type*} [CommRing R] {m : ℕ} (s : R)
    (c : (Fin m → R) × (Fin m → R)) :
    (rlweIdealSimd R m s).dec c = c.1 + c.2 * fun _ ↦ s := by rfl

end SimdHE

/-! ### Row-Major Matrix Encoding and Vector-Column Embedding -/

section RowMajorEncoding

variable {R : Type*}

/-- Index bound `d * i + j < d * d` for row-major coordinates `(i, j) : Fin d × Fin d`. -/
theorem rowMajorIdx_lt {d : ℕ} (i j : Fin d) : d * i.1 + j.1 < d * d := by
  calc d * i.1 + j.1 < d * i.1 + d := Nat.add_lt_add_left j.2 _
    _ = d * (i.1 + 1) := by ring
    _ ≤ d * d := Nat.mul_le_mul_left d i.2

/-- Row-major encoding of a `d × d` matrix `A` as a length-`d²` vector: entry `(i, j)` sits at
index `d * i + j` (`main.tex:358, 375-386`). -/
def rowMajorEncode {d : ℕ} (A : Matrix (Fin d) (Fin d) R) : Fin (d * d) → R :=
  fun r ↦
    have hd : 0 < d := by
      by_contra h
      have h0 : d = 0 := Nat.eq_zero_of_not_pos h
      exact absurd r.2 (by simp [h0])
    A ⟨r.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr r.2⟩ ⟨r.1 % d, Nat.mod_lt r.1 hd⟩

/-- Row-major decoding of a length-`d²` vector back to a `d × d` matrix:
`(rowMajorDecode v) i j = v (d * i + j)`. -/
def rowMajorDecode {d : ℕ} (v : Fin (d * d) → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦
    v ⟨d * i.1 + j.1, by
      calc d * i.1 + j.1 < d * i.1 + d := Nat.add_lt_add_left j.2 _
        _ = d * (i.1 + 1) := by ring
        _ ≤ d * d := Nat.mul_le_mul_left d i.2⟩

/-- Evaluation of `rowMajorEncode A` at `d * i + j`. -/
@[simp]
theorem rowMajorEncode_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) R) (i j : Fin d)
    (h : d * i.1 + j.1 < d * d) :
    rowMajorEncode A ⟨d * i.1 + j.1, h⟩ = A i j := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [rowMajorEncode]
  congr 1
  · apply Fin.ext
    dsimp only
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero]
  · apply Fin.ext
    dsimp only
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Evaluation of `rowMajorDecode v` at `(i, j)`. -/
@[simp]
theorem rowMajorDecode_apply {d : ℕ} (v : Fin (d * d) → R) (i j : Fin d) :
    rowMajorDecode v i j = v ⟨d * i.1 + j.1, by
      calc d * i.1 + j.1 < d * i.1 + d := Nat.add_lt_add_left j.2 _
        _ = d * (i.1 + 1) := by ring
        _ ≤ d * d := Nat.mul_le_mul_left d i.2⟩ := by rfl

@[simp]
theorem rowMajorDecode_encode {d : ℕ} (A : Matrix (Fin d) (Fin d) R) :
    rowMajorDecode (rowMajorEncode A) = A := by
  ext i j
  simp [rowMajorDecode_apply]

@[simp]
theorem rowMajorEncode_decode {d : ℕ} (v : Fin (d * d) → R) :
    rowMajorEncode (rowMajorDecode v) = v := by
  ext r
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := Nat.eq_zero_of_not_pos h
    exact absurd r.2 (by simp [h0])
  simp only [rowMajorEncode, rowMajorDecode, Matrix.of_apply]
  congr 1
  ext
  exact Nat.div_add_mod r.1 d

/-- `rowMajorEncode` is a linear equivalence `Matrix (Fin d) (Fin d) R ≃ₗ[R] (Fin (d * d) → R)`. -/
def rowMajorEquiv (R : Type*) [Semiring R] (d : ℕ) :
    Matrix (Fin d) (Fin d) R ≃ₗ[R] (Fin (d * d) → R) where
  toFun := rowMajorEncode
  invFun := rowMajorDecode
  left_inv := rowMajorDecode_encode
  right_inv := rowMajorEncode_decode
  map_add' A B := by
    ext r
    simp [rowMajorEncode]
  map_smul' c A := by
    ext r
    simp [rowMajorEncode]

@[simp]
theorem rowMajorEquiv_apply (R : Type*) [Semiring R] {d : ℕ} (A : Matrix (Fin d) (Fin d) R) :
    rowMajorEquiv R d A = rowMajorEncode A := by rfl

@[simp]
theorem rowMajorEquiv_symm_apply (R : Type*) [Semiring R] {d : ℕ} (v : Fin (d * d) → R) :
    (rowMajorEquiv R d).symm v = rowMajorDecode v := by rfl

theorem rowMajorEncode_add [Add R] {d : ℕ} (A B : Matrix (Fin d) (Fin d) R) :
    rowMajorEncode (A + B) = rowMajorEncode A + rowMajorEncode B := by
  ext r
  simp [rowMajorEncode]

theorem rowMajorEncode_sub [Sub R] {d : ℕ} (A B : Matrix (Fin d) (Fin d) R) :
    rowMajorEncode (A - B) = rowMajorEncode A - rowMajorEncode B := by
  ext r
  simp [rowMajorEncode]

theorem rowMajorEncode_smul [Semiring R] {d : ℕ} (a : R) (A : Matrix (Fin d) (Fin d) R) :
    rowMajorEncode (a • A) = (fun _ ↦ a) * rowMajorEncode A := by
  ext r
  simp [rowMajorEncode]

end RowMajorEncoding

section ReplicateCol

variable {R : Type*}

/-- Embed a vector `x : Fin d → R` into a `d × d` matrix by replicating `x` across every column,
so that `Q * replicateColVec x = replicateColVec (Q *ᵥ x)` and linear combinations are preserved
across encrypted GD / AGD iterations (`main.tex:302-326`). -/
def replicateColVec {d : ℕ} (x : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i _ ↦ x i

@[simp]
theorem replicateColVec_apply {d : ℕ} (x : Fin d → R) (i j : Fin d) :
    replicateColVec x i j = x i := by rfl

theorem replicateColVec_add [Add R] {d : ℕ} (x y : Fin d → R) :
    replicateColVec (x + y) = replicateColVec x + replicateColVec y := by
  ext i j
  simp [replicateColVec]

theorem replicateColVec_sub [Sub R] {d : ℕ} (x y : Fin d → R) :
    replicateColVec (x - y) = replicateColVec x - replicateColVec y := by
  ext i j
  simp [replicateColVec]

theorem replicateColVec_smul [Semiring R] {d : ℕ} (c : R) (x : Fin d → R) :
    replicateColVec (c • x) = c • replicateColVec x := by
  ext i j
  simp [replicateColVec]

/-- Matrix multiplication of `Q` with `replicateColVec x` equals `replicateColVec (Q *ᵥ x)`. -/
theorem mul_replicateColVec [Semiring R] {d : ℕ} (Q : Matrix (Fin d) (Fin d) R) (x : Fin d → R) :
    Q * replicateColVec x = replicateColVec (Q *ᵥ x) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, replicateColVec]

/-- Extracting column `0` from `rowMajorDecode` recovers `x` from
`rowMajorEncode (replicateColVec x)` for `d > 0`. -/
theorem rowMajorDecode_replicateColVec_colZero {d : ℕ} (hd : 0 < d) (x : Fin d → R) :
    (fun i ↦ rowMajorDecode (rowMajorEncode (replicateColVec x)) i ⟨0, hd⟩) = x := by
  ext i
  rw [rowMajorDecode_encode, replicateColVec_apply]

end ReplicateCol

end Papers.arxiv_2309_01559

end
