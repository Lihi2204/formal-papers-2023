module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola, "On
   global solvability of a class of possibly nonconvex QCQP problems in Hilbert spaces",
   arXiv:2302.07004 (v1), https://arxiv.org/abs/2302.07004. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Definitions for Possibly Nonconvex QCQP Problems in Hilbert Spaces

This module defines quadratic forms, quadratic functionals, generalized image sets, and general,
scalar, and weighted-scalar quadratically constrained quadratic programming (QCQP) problems on real
Hilbert spaces under standard Lean axioms, together with calculus, convexity, Lagrangian,
Fritz-John, and Karush-Kuhn-Tucker (KKT) predicates and simplification lemmas.

## Main declarations

* Quadratic forms and functionals on real inner product and Hilbert spaces:
  `IsNonnegQuadForm`, `isNonnegQuadForm_def`, `isNonnegQuadForm_iff`, `isNonnegQuadForm_zero`,
  `IsNonnegQuadForm.add`, `IsNonnegQuadForm.smul`, `IsNonnegQuadForm.sum`,
  `isNonnegQuadForm_smul_id_iff`, `isPositive_iff_isNonnegQuadForm`,
  `IsPosQuadForm`, `isPosQuadForm_def`, `isPosQuadForm_iff`, `IsPosQuadForm.isNonnegQuadForm`,
  `isPosQuadForm_id`, `IsPosDefQuadForm`, `isPosDefQuadForm_def`, `isPosDefQuadForm_iff`,
  `IsPosDefQuadForm.isPosQuadForm`, `IsPosDefQuadForm.isNonnegQuadForm`, `isPosDefQuadForm_id`,
  `quadFunctional`, `quadFunctional_def`, `quadFunctional_apply`,
  `quadFunctionalRaw`, `quadFunctionalRaw_def`, `quadFunctionalRaw_apply`,
  `quadFunctionalRaw_eq_quadFunctional`, `quadFunctional_eq_quadFunctionalRaw`,
  `quadFunctional_add`, `quadFunctional_smul`, `quadFunctional_sum`,
  `quadFunctionalRaw_add`, `quadFunctionalRaw_smul`, `quadFunctionalRaw_sum`,
  `hasGradientAt_quadFunctional`, `hasGradientAt_quadFunctional_of_isSelfAdjoint`,
  `differentiable_quadFunctional`, `gradient_quadFunctional_of_isSelfAdjoint`,
  `convexOn_univ_quadFunctional_iff`, `isNonnegQuadForm_of_bddBelow_quadFunctional`,
  `normOp`, `normOp_def`, `normOp_nonneg`, `normOp_sq`, `normOp_sq_of_isNonnegQuadForm`.
* Positive orthant and generalized image sets in finite-dimensional Euclidean space:
  `posOrthant`, `posOrthant_def`, `mem_posOrthant_iff`, `convex_posOrthant`, `zero_mem_posOrthant`,
  `strictPosOrthant`, `strictPosOrthant_def`, `mem_strictPosOrthant_iff`,
  `isOpen_strictPosOrthant`, `convex_strictPosOrthant`, `strictPosOrthant_nonempty`,
  `interior_posOrthant`, `evalVec`, `evalVec_def`, `evalVec_apply`, `imageSet`, `imageSet_def`,
  `mem_imageSet_iff`, `generalizedImageSet`, `generalizedImageSet_def`,
  `mem_generalizedImageSet_iff`, `isOpen_generalizedImageSet`, `generalizedImageSet_nonempty`,
  `affineSpan_generalizedImageSet`.
* General, scalar, and weighted-scalar QCQP problem structures and optimality predicates:
  `QCQPProblem` (`objective`, `objective_def`, `objective_apply`, `hasGradientAt_objective`,
  `gradient_objective`, `differentiable_objective`, `convexOn_univ_objective_iff`, `constraint`,
  `constraint_def`, `constraint_apply`, `hasGradientAt_constraint`, `gradient_constraint`,
  `differentiable_constraint`, `convexOn_univ_constraint_iff`, `feasibleSet`, `feasibleSet_def`,
  `IsFeasible`, `isFeasible_def`, `isFeasible_iff`, `mem_feasibleSet_iff`, `IsGlobalMin`,
  `isGlobalMin_def`, `isGlobalMin_iff`, `shiftedCollection`, `shiftedCollection_def`,
  `shiftedCollection_zero`, `shiftedCollection_succ`, `shiftedCollection_zero_eq_quadFunctional`,
  `omega0`, `omega0_def`, `mem_omega0_iff`, `mem_omega0_iff_zero_succ`, `isOpen_omega0`,
  `omega0_nonempty`, `PreliminaryAssumption`, `preliminaryAssumption_def`,
  `preliminaryAssumption_iff`, `HasSlaterPoint`, `hasSlaterPoint_def`, `hasSlaterPoint_iff`,
  `lagrangian`, `lagrangian_def`, `lagrangian_apply`, `lagrangian_eq_quadFunctional`,
  `hasGradientAt_lagrangian`, `gradient_lagrangian`, `convexOn_univ_lagrangian_iff`,
  `fritzJohnLagrangian`, `fritzJohnLagrangian_def`, `fritzJohnLagrangian_apply`,
  `fritzJohnLagrangian_one`, `fritzJohnLagrangian_eq_quadFunctional`,
  `hasGradientAt_fritzJohnLagrangian`, `gradient_fritzJohnLagrangian`,
  `convexOn_univ_fritzJohnLagrangian_iff`, `IsFritzJohnMultiplier`, `isFritzJohnMultiplier_def`,
  `isFritzJohnMultiplier_iff`, `IsFritzJohnPoint`, `isFritzJohnPoint_def`, `isFritzJohnPoint_iff`,
  `IsKKTMultiplier`, `isKKTMultiplier_def`, `isKKTMultiplier_iff`, `IsKKTPoint`, `isKKTPoint_def`,
  `isKKTPoint_iff`),
  `ScalarQCQPProblem` (`toQCQP`, `toQCQP_quadObj`, `toQCQP_linObj`, `toQCQP_constObj`,
  `toQCQP_quadConstr`, `toQCQP_linConstr`, `toQCQP_constConstr`, `toQCQP_objective`,
  `toQCQP_constraint`, `gradient_toQCQP_lagrangian`, `linearCoeffFamily`, `linearCoeffFamily_def`,
  `linearCoeffFamily_zero`, `linearCoeffFamily_succ`, `RankCondition`, `rankCondition_def`,
  `rankCondition_iff`, `IsScalarKKTMultiplier`, `isScalarKKTMultiplier_def`,
  `isScalarKKTMultiplier_iff`, `IsScalarKKTPoint`, `isScalarKKTPoint_def`, `isScalarKKTPoint_iff`),
  `WeightedScalarQCQPProblem` (`toQCQP`, `toQCQP_quadObj`, `toQCQP_linObj`, `toQCQP_constObj`,
  `toQCQP_quadConstr`, `toQCQP_linConstr`, `toQCQP_constConstr`, `toQCQP_objective`,
  `toQCQP_constraint`, `toQCQP_objective_eq_normOp`, `toQCQP_constraint_eq_normOp`,
  `linearCoeffFamily`, `linearCoeffFamily_def`, `linearCoeffFamily_zero`, `linearCoeffFamily_succ`,
  `RankCondition`, `rankCondition_def`, `rankCondition_iff`).

## Source correspondence

* `\label{QCQP1}` (Section 1): `QCQPProblem`, `QCQPProblem.objective`, `QCQPProblem.constraint`,
  `QCQPProblem.feasibleSet`, `QCQPProblem.IsFeasible`, `QCQPProblem.IsGlobalMin`, `quadFunctional`.
* `\label{assumaI}` and `\label{QCQP2}` (Section 1): `ScalarQCQPProblem`,
  `ScalarQCQPProblem.toQCQP`.
* Definition 1 and Proposition 3.71 citation (Section 1): `IsNonnegQuadForm`, `IsPosQuadForm`,
  `convexOn_univ_quadFunctional_iff`.
* `\label{kkt0}` and `\label{kkt}` (Sections 1 and 3): `QCQPProblem.IsKKTMultiplier`,
  `QCQPProblem.IsKKTPoint`.
* `\label{GIS}` and `\label{eq: image set gianessi}` (Section 1): `posOrthant`,
  `strictPosOrthant`, `interior_posOrthant`, `evalVec`, `imageSet`, `generalizedImageSet`,
  `QCQPProblem.shiftedCollection`, `QCQPProblem.omega0`.
* `\label{preliminaryassumpt}` (Section 1): `QCQPProblem.PreliminaryAssumption`.
* `\label{eq:functionals}` (Section 3): `quadFunctionalRaw`.
* `\label{fritzjohn}`, `\label{lagqcqp}` (Section 3):
  `QCQPProblem.IsFritzJohnMultiplier`, `QCQPProblem.IsFritzJohnPoint`,
  `QCQPProblem.HasSlaterPoint`, `QCQPProblem.fritzJohnLagrangian`, `QCQPProblem.lagrangian`.
* `\label{omega0isconvex}` and `\label{kkt2}` (Section 4): `ScalarQCQPProblem.linearCoeffFamily`,
  `ScalarQCQPProblem.RankCondition`, `ScalarQCQPProblem.IsScalarKKTMultiplier`,
  `ScalarQCQPProblem.IsScalarKKTPoint`.
* Remark 5 and `\label{assumaI1}` (Section 4): `IsPosDefQuadForm`, `normOp`,
  `WeightedScalarQCQPProblem`.

## Formalization Notes

* In `\label{kkt}` (Section 3) and `\label{kkt2}` (Section 4), the multiplier vector `γ` is written
  in `\mathbb{R}^m_+ \setminus \{0\}`, whereas `\label{kkt0}` (Section 1) allows `γ = 0` when an
  unconstrained global minimizer is strictly feasible; `QCQPProblem.IsKKTMultiplier` and
  `ScalarQCQPProblem.IsScalarKKTMultiplier` follow `\label{kkt0}` (`∀ k, 0 ≤ γ k`).
* In `\label{kkt2}` `(i)` (Section 4), the displayed stationarity equation omits the factor `2` on
  `b_J` and `b_k` and the multiplier `γ_k` inside the sum; `ScalarQCQPProblem.IsScalarKKTMultiplier`
  uses the exact Lagrangian gradient
  `(2 * a_J) • x^* + 2 • b_J + ∑ k, γ_k • ((2 * a_k) • x^* + 2 • b_k) = 0`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2302_07004

/-! ### Quadratic forms and functionals on inner product spaces -/

section QuadForms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic form `x ↦ ⟪x, A x⟫_ℝ` associated with a continuous linear operator `A` is
nonnegative if `0 ≤ ⟪x, A x⟫_ℝ` for every `x : H`. -/
def IsNonnegQuadForm (A : H →L[ℝ] H) : Prop :=
  ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ

/-- Definitional unfolding of `IsNonnegQuadForm`. -/
theorem isNonnegQuadForm_def (A : H →L[ℝ] H) :
    IsNonnegQuadForm A = ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ :=
  rfl

/-- Characterization of `IsNonnegQuadForm` by pointwise nonnegativity of `⟪x, A x⟫_ℝ`. -/
@[simp, grind =]
theorem isNonnegQuadForm_iff {A : H →L[ℝ] H} :
    IsNonnegQuadForm A ↔ ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ :=
  Iff.rfl

/-- The zero continuous linear operator defines a nonnegative quadratic form. -/
theorem isNonnegQuadForm_zero : IsNonnegQuadForm (0 : H →L[ℝ] H) := by
  intro x
  simp

/-- The sum of two operators with nonnegative quadratic forms has a nonnegative quadratic form. -/
theorem IsNonnegQuadForm.add {A B : H →L[ℝ] H}
    (hA : IsNonnegQuadForm A) (hB : IsNonnegQuadForm B) :
    IsNonnegQuadForm (A + B) := by
  intro x
  rw [add_apply, inner_add_right]
  exact add_nonneg (hA x) (hB x)

/-- Nonnegative scalar multiplication preserves `IsNonnegQuadForm`. -/
theorem IsNonnegQuadForm.smul {A : H →L[ℝ] H} (hA : IsNonnegQuadForm A) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegQuadForm (c • A) := by
  intro x
  rw [smul_apply, inner_smul_right]
  exact mul_nonneg hc (hA x)

/-- Finite sums preserve `IsNonnegQuadForm`. -/
theorem IsNonnegQuadForm.sum {ι : Type*} {s : Finset ι} {A : ι → H →L[ℝ] H}
    (h : ∀ i ∈ s, IsNonnegQuadForm (A i)) :
    IsNonnegQuadForm (∑ i ∈ s, A i) := by
  intro x
  rw [sum_apply, inner_sum]
  exact Finset.sum_nonneg fun i hi ↦ h i hi x

/-- On a nontrivial real inner product space, `a • id` has a nonnegative quadratic form if and only
if `0 ≤ a`. -/
theorem isNonnegQuadForm_smul_id_iff [Nontrivial H] (a : ℝ) :
    IsNonnegQuadForm (a • ContinuousLinearMap.id ℝ H) ↔ 0 ≤ a := by
  refine ⟨fun h ↦ ?_, fun ha x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx' : 0 ≤ a * ‖x‖ ^ 2 := by
      simpa [smul_apply, inner_smul_right, real_inner_self_eq_norm_sq] using h x
    have hpos : 0 < ‖x‖ ^ 2 := by positivity [norm_pos_iff.mpr hx]
    exact nonneg_of_mul_nonneg_left hx' hpos
  · simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    exact mul_nonneg ha real_inner_self_nonneg

/-- On a real Hilbert space, a self-adjoint continuous linear operator is positive in the operator
sense if and only if its quadratic form is nonnegative. -/
theorem isPositive_iff_isNonnegQuadForm [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) :
    A.IsPositive ↔ IsNonnegQuadForm A := by
  rw [ContinuousLinearMap.isPositive_iff', isNonnegQuadForm_iff, and_iff_right hA]
  exact forall_congr' fun x ↦ by rw [real_inner_comm]

/-- The quadratic form `x ↦ ⟪x, A x⟫_ℝ` is strictly positive on nonzero vectors if `0 < ⟪x, A x⟫_ℝ`
for every `x ≠ 0`. -/
def IsPosQuadForm (A : H →L[ℝ] H) : Prop :=
  ∀ x : H, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ

/-- Definitional unfolding of `IsPosQuadForm`. -/
theorem isPosQuadForm_def (A : H →L[ℝ] H) :
    IsPosQuadForm A = ∀ x : H, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ :=
  rfl

/-- Characterization of `IsPosQuadForm` by positivity of `⟪x, A x⟫_ℝ` on nonzero vectors. -/
@[simp, grind =]
theorem isPosQuadForm_iff {A : H →L[ℝ] H} :
    IsPosQuadForm A ↔ ∀ x : H, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ :=
  Iff.rfl

/-- Every positive quadratic form is nonnegative. -/
theorem IsPosQuadForm.isNonnegQuadForm {A : H →L[ℝ] H} (hA : IsPosQuadForm A) :
    IsNonnegQuadForm A := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hA x hx).le

/-- The identity continuous linear operator defines a positive quadratic form. -/
theorem isPosQuadForm_id : IsPosQuadForm (ContinuousLinearMap.id ℝ H) := by
  intro x hx
  simpa using real_inner_self_pos.mpr hx

/-- The quadratic form `x ↦ ⟪x, A x⟫_ℝ` is positive definite (coercive) if there exists `α > 0`
such that `α * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ` for all `x : H`. -/
def IsPosDefQuadForm (A : H →L[ℝ] H) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ

/-- Definitional unfolding of `IsPosDefQuadForm`. -/
theorem isPosDefQuadForm_def (A : H →L[ℝ] H) :
    IsPosDefQuadForm A = ∃ α : ℝ, 0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ :=
  rfl

/-- Characterization of `IsPosDefQuadForm` via a positive coercivity constant. -/
@[simp, grind =]
theorem isPosDefQuadForm_iff {A : H →L[ℝ] H} :
    IsPosDefQuadForm A ↔ ∃ α : ℝ, 0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ :=
  Iff.rfl

/-- Every positive definite quadratic form is positive on nonzero vectors. -/
theorem IsPosDefQuadForm.isPosQuadForm {A : H →L[ℝ] H} (hA : IsPosDefQuadForm A) :
    IsPosQuadForm A := by
  obtain ⟨α, hα, h⟩ := hA
  intro x hx
  have hpos : 0 < α * ‖x‖ ^ 2 := by positivity [norm_pos_iff.mpr hx]
  exact hpos.trans_le (h x)

/-- Every positive definite quadratic form is nonnegative. -/
theorem IsPosDefQuadForm.isNonnegQuadForm {A : H →L[ℝ] H} (hA : IsPosDefQuadForm A) :
    IsNonnegQuadForm A :=
  hA.isPosQuadForm.isNonnegQuadForm

/-- The identity operator defines a positive definite quadratic form with coercivity constant `1`.
-/
theorem isPosDefQuadForm_id : IsPosDefQuadForm (ContinuousLinearMap.id ℝ H) :=
  ⟨1, one_pos, fun _ ↦ by simp⟩

/-- Quadratic functional `x ↦ ⟪x, A x⟫_ℝ + 2 * ⟪b, x⟫_ℝ + c` with factor `2` on the linear term.
-/
def quadFunctional (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) : ℝ :=
  ⟪x, A x⟫_ℝ + 2 * ⟪b, x⟫_ℝ + c

/-- Definitional unfolding of `quadFunctional`. -/
theorem quadFunctional_def (A : H →L[ℝ] H) (b : H) (c : ℝ) :
    quadFunctional A b c = fun x ↦ ⟪x, A x⟫_ℝ + 2 * ⟪b, x⟫_ℝ + c :=
  rfl

/-- Pointwise evaluation of `quadFunctional`. -/
@[simp, grind =]
theorem quadFunctional_apply (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) :
    quadFunctional A b c x = ⟪x, A x⟫_ℝ + 2 * ⟪b, x⟫_ℝ + c :=
  rfl

/-- Quadratic functional `x ↦ ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c` without the factor `2` on the linear term.
-/
def quadFunctionalRaw (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) : ℝ :=
  ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c

/-- Definitional unfolding of `quadFunctionalRaw`. -/
theorem quadFunctionalRaw_def (A : H →L[ℝ] H) (b : H) (c : ℝ) :
    quadFunctionalRaw A b c = fun x ↦ ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c :=
  rfl

/-- Pointwise evaluation of `quadFunctionalRaw`. -/
@[simp, grind =]
theorem quadFunctionalRaw_apply (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) :
    quadFunctionalRaw A b c x = ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c :=
  rfl

/-- Expresses `quadFunctionalRaw` as `quadFunctional` by halving the linear coefficient vector. -/
theorem quadFunctionalRaw_eq_quadFunctional (A : H →L[ℝ] H) (b : H) (c : ℝ) :
    quadFunctionalRaw A b c = quadFunctional A ((2⁻¹ : ℝ) • b) c := by
  ext x
  simp [real_inner_smul_left]

/-- Expresses `quadFunctional` as `quadFunctionalRaw` by doubling the linear coefficient vector. -/
theorem quadFunctional_eq_quadFunctionalRaw (A : H →L[ℝ] H) (b : H) (c : ℝ) :
    quadFunctional A b c = quadFunctionalRaw A ((2 : ℝ) • b) c := by
  ext x
  simp [real_inner_smul_left]

/-- Additivity of `quadFunctional` in the parameters `(A, b, c)`. -/
theorem quadFunctional_add (A₁ A₂ : H →L[ℝ] H) (b₁ b₂ : H) (c₁ c₂ : ℝ) (x : H) :
    quadFunctional (A₁ + A₂) (b₁ + b₂) (c₁ + c₂) x =
      quadFunctional A₁ b₁ c₁ x + quadFunctional A₂ b₂ c₂ x := by
  simp only [quadFunctional_apply, add_apply, inner_add_right, inner_add_left]
  ring

/-- Homogeneity of `quadFunctional` in the parameters `(A, b, c)`. -/
theorem quadFunctional_smul (r : ℝ) (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) :
    quadFunctional (r • A) (r • b) (r * c) x = r * quadFunctional A b c x := by
  simp only [quadFunctional_apply, smul_apply, inner_smul_right, real_inner_smul_left]
  ring

/-- Finite-sum linearity of `quadFunctional` in the parameters `(A, b, c)`. -/
theorem quadFunctional_sum {ι : Type*} (s : Finset ι) (A : ι → H →L[ℝ] H) (b : ι → H)
    (c : ι → ℝ) (x : H) :
    quadFunctional (∑ i ∈ s, A i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) x =
      ∑ i ∈ s, quadFunctional (A i) (b i) (c i) x := by
  simp only [quadFunctional_apply, sum_apply, inner_sum, sum_inner, Finset.mul_sum,
    Finset.sum_add_distrib]

/-- Additivity of `quadFunctionalRaw` in the parameters `(A, b, c)`. -/
theorem quadFunctionalRaw_add (A₁ A₂ : H →L[ℝ] H) (b₁ b₂ : H) (c₁ c₂ : ℝ) (x : H) :
    quadFunctionalRaw (A₁ + A₂) (b₁ + b₂) (c₁ + c₂) x =
      quadFunctionalRaw A₁ b₁ c₁ x + quadFunctionalRaw A₂ b₂ c₂ x := by
  simp only [quadFunctionalRaw_apply, add_apply, inner_add_right, inner_add_left]
  ring

/-- Homogeneity of `quadFunctionalRaw` in the parameters `(A, b, c)`. -/
theorem quadFunctionalRaw_smul (r : ℝ) (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) :
    quadFunctionalRaw (r • A) (r • b) (r * c) x = r * quadFunctionalRaw A b c x := by
  simp only [quadFunctionalRaw_apply, smul_apply, inner_smul_right, real_inner_smul_left]
  ring

/-- Finite-sum linearity of `quadFunctionalRaw` in the parameters `(A, b, c)`. -/
theorem quadFunctionalRaw_sum {ι : Type*} (s : Finset ι) (A : ι → H →L[ℝ] H) (b : ι → H)
    (c : ι → ℝ) (x : H) :
    quadFunctionalRaw (∑ i ∈ s, A i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) x =
      ∑ i ∈ s, quadFunctionalRaw (A i) (b i) (c i) x := by
  simp only [quadFunctionalRaw_apply, sum_apply, inner_sum, sum_inner, Finset.sum_add_distrib]

/-- Every quadratic functional `quadFunctional A b c` is Fréchet differentiable on `H`. -/
theorem differentiable_quadFunctional (A : H →L[ℝ] H) (b : H) (c : ℝ) :
    Differentiable ℝ (quadFunctional A b c) := by
  rw [quadFunctional_def]
  exact ((differentiable_id.inner ℝ A.differentiable).add
    (((differentiable_const b).inner ℝ differentiable_id).const_mul 2)).add
    (differentiable_const c)

/-- If a quadratic functional `quadFunctional A b c` is bounded below on `H`, then the quadratic
form of `A` is nonnegative. -/
theorem isNonnegQuadForm_of_bddBelow_quadFunctional {A : H →L[ℝ] H} {b : H} {c lb : ℝ}
    (h : ∀ x : H, lb ≤ quadFunctional A b c x) :
    IsNonnegQuadForm A := by
  intro x
  by_contra hx
  have hneg : 0 < -⟪x, A x⟫_ℝ := neg_pos.mpr (lt_of_not_ge hx)
  let t : ℝ := max 1 ((c - lb + 1) / -⟪x, A x⟫_ℝ)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : (c - lb + 1) / -⟪x, A x⟫_ℝ ≤ t := le_max_right _ _
  have hpos : lb ≤ t ^ 2 * ⟪x, A x⟫_ℝ + 2 * t * ⟪b, x⟫_ℝ + c := by
    have ht := h (t • x)
    simp only [quadFunctional_apply, map_smul, real_inner_smul_left, real_inner_smul_right] at ht
    linarith [show t * (t * ⟪x, A x⟫_ℝ) = t ^ 2 * ⟪x, A x⟫_ℝ by ring,
      show 2 * (t * ⟪b, x⟫_ℝ) = 2 * t * ⟪b, x⟫_ℝ by ring]
  have hneg_eval : lb ≤ t ^ 2 * ⟪x, A x⟫_ℝ - 2 * t * ⟪b, x⟫_ℝ + c := by
    have ht := h ((-t) • x)
    simp only [quadFunctional_apply, map_smul, real_inner_smul_left, real_inner_smul_right] at ht
    linarith [show -t * (-t * ⟪x, A x⟫_ℝ) = t ^ 2 * ⟪x, A x⟫_ℝ by ring,
      show 2 * (-t * ⟪b, x⟫_ℝ) = -(2 * t * ⟪b, x⟫_ℝ) by ring]
  have hsum : lb - c ≤ t ^ 2 * ⟪x, A x⟫_ℝ := by linarith
  have hmul : c - lb + 1 ≤ t * -⟪x, A x⟫_ℝ := (div_le_iff₀ hneg).mp ht2
  have htsq : t ≤ t ^ 2 := by nlinarith
  have hsq : t * -⟪x, A x⟫_ℝ ≤ t ^ 2 * -⟪x, A x⟫_ℝ :=
    mul_le_mul_of_nonneg_right htsq hneg.le
  linarith

/-- Gradient of `quadFunctional A b c` on a real Hilbert space at a point `x`. -/
theorem hasGradientAt_quadFunctional [CompleteSpace H] (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) :
    HasGradientAt (quadFunctional A b c)
      (A x + (ContinuousLinearMap.adjoint A) x + (2 : ℝ) • b) x := by
  rw [hasGradientAt_iff_hasFDerivAt, quadFunctional_def]
  have hquad : HasFDerivAt (fun y : H ↦ ⟪y, A y⟫_ℝ)
      ((fderivInnerCLM ℝ (x, A x)).comp ((ContinuousLinearMap.id ℝ H).prod A)) x :=
    (hasFDerivAt_id x).inner ℝ A.hasFDerivAt
  have hlin : HasFDerivAt (fun y : H ↦ 2 * ⟪b, y⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ H b) x :=
    (InnerProductSpace.toDual ℝ H b).hasFDerivAt.const_mul (2 : ℝ)
  have hconst : HasFDerivAt (fun _ : H ↦ c) (0 : H →L[ℝ] ℝ) x := hasFDerivAt_const c x
  convert (hquad.add hlin).add hconst using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    smul_apply, fderivInnerCLM_apply, inner_add_left, real_inner_smul_left, smul_eq_mul, add_zero]
  rw [← A.adjoint_inner_left v x, real_inner_comm v (A x)]
  ring

/-- Gradient of `quadFunctional A b c` when `A` is self-adjoint: `∇ q(x) = 2 A x + 2 b`. -/
theorem hasGradientAt_quadFunctional_of_isSelfAdjoint [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (b : H) (c : ℝ) (x : H) :
    HasGradientAt (quadFunctional A b c) ((2 : ℝ) • A x + (2 : ℝ) • b) x := by
  convert hasGradientAt_quadFunctional A b c x using 1
  rw [hA.adjoint_eq, two_smul]

/-- Explicit formula for `gradient (quadFunctional A b c) x` when `A` is self-adjoint. -/
theorem gradient_quadFunctional_of_isSelfAdjoint [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (b : H) (c : ℝ) (x : H) :
    gradient (quadFunctional A b c) x = (2 : ℝ) • A x + (2 : ℝ) • b :=
  (hasGradientAt_quadFunctional_of_isSelfAdjoint hA b c x).gradient

/-- For a self-adjoint operator `A` on a real Hilbert space, `quadFunctional A b c` is convex on
`Set.univ` if and only if the quadratic form of `A` is nonnegative. -/
theorem convexOn_univ_quadFunctional_iff [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (b : H) (c : ℝ) :
    ConvexOn ℝ Set.univ (quadFunctional A b c) ↔ IsNonnegQuadForm A := by
  have hident : ∀ (x y : H) (u v : ℝ), u + v = 1 →
      u * quadFunctional A b c x + v * quadFunctional A b c y -
        quadFunctional A b c (u • x + v • y) = u * v * ⟪x - y, A (x - y)⟫_ℝ := by
    intro x y u v huv
    have hsym : ⟪y, A x⟫_ℝ = ⟪x, A y⟫_ℝ :=
      (real_inner_comm (A x) y).trans (hA.isSymmetric x y)
    have hv : v = 1 - u := eq_sub_of_add_eq' huv
    subst hv
    simp only [quadFunctional_apply, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
    ring
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩⟩
  · have hconv := h.2 (x := x) trivial (y := 0) trivial
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    have hid := hident x 0 (1 / 2) (1 / 2) (by norm_num)
    simp only [sub_zero] at hid
    linarith
  · simp only [smul_eq_mul]
    have hid := hident x y u v huv
    have hnn : 0 ≤ u * v * ⟪x - y, A (x - y)⟫_ℝ :=
      mul_nonneg (mul_nonneg hu hv) (h (x - y))
    linarith

/-- Energy expression `√⟪x, A x⟫_ℝ` associated with a continuous linear operator `A` on `H`. -/
def normOp (A : H →L[ℝ] H) (x : H) : ℝ :=
  √⟪x, A x⟫_ℝ

/-- Definitional unfolding of `normOp`. -/
theorem normOp_def (A : H →L[ℝ] H) (x : H) :
    normOp A x = √⟪x, A x⟫_ℝ :=
  rfl

/-- `normOp A x` is always nonnegative. -/
theorem normOp_nonneg (A : H →L[ℝ] H) (x : H) : 0 ≤ normOp A x :=
  Real.sqrt_nonneg _

/-- Squaring `normOp A x` recovers `⟪x, A x⟫_ℝ` whenever `0 ≤ ⟪x, A x⟫_ℝ`. -/
@[simp]
theorem normOp_sq {A : H →L[ℝ] H} {x : H} (h : 0 ≤ ⟪x, A x⟫_ℝ) :
    normOp A x ^ 2 = ⟪x, A x⟫_ℝ :=
  Real.sq_sqrt h

/-- Squaring `normOp A x` recovers `⟪x, A x⟫_ℝ` when `A` has a nonnegative quadratic form. -/
theorem normOp_sq_of_isNonnegQuadForm {A : H →L[ℝ] H} (hA : IsNonnegQuadForm A) (x : H) :
    normOp A x ^ 2 = ⟪x, A x⟫_ℝ :=
  normOp_sq (hA x)

end QuadForms

/-! ### Positive orthant and generalized image sets -/

section GeneralizedImageSet

/-- The nonnegative orthant `ℝ^n_+` in `EuclideanSpace ℝ (Fin n)`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ k : Fin n, 0 ≤ y k}

/-- Definitional unfolding of `posOrthant`. -/
theorem posOrthant_def (n : ℕ) :
    posOrthant n = {y | ∀ k : Fin n, 0 ≤ y k} :=
  rfl

/-- Membership in `posOrthant n` means every coordinate is nonnegative. -/
@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posOrthant n ↔ ∀ k : Fin n, 0 ≤ y k :=
  Iff.rfl

/-- The nonnegative orthant `posOrthant n` is convex. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb _ k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

/-- The zero vector belongs to `posOrthant n`. -/
theorem zero_mem_posOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ posOrthant n :=
  fun _ ↦ le_rfl

/-- The strictly positive orthant in `EuclideanSpace ℝ (Fin n)`. -/
def strictPosOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ k : Fin n, 0 < y k}

/-- Definitional unfolding of `strictPosOrthant`. -/
theorem strictPosOrthant_def (n : ℕ) :
    strictPosOrthant n = {y | ∀ k : Fin n, 0 < y k} :=
  rfl

/-- Membership in `strictPosOrthant n` means every coordinate is strictly positive. -/
@[simp, grind =]
theorem mem_strictPosOrthant_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ strictPosOrthant n ↔ ∀ k : Fin n, 0 < y k :=
  Iff.rfl

/-- The strictly positive orthant `strictPosOrthant n` is open. -/
theorem isOpen_strictPosOrthant (n : ℕ) : IsOpen (strictPosOrthant n) := by
  have hEq : strictPosOrthant n =
      ⋂ k : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) ⁻¹' Set.Ioi 0 := by
    ext y
    simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k)

/-- The strictly positive orthant `strictPosOrthant n` is convex. -/
theorem convex_strictPosOrthant (n : ℕ) : Convex ℝ (strictPosOrthant n) := by
  intro x hx y hy a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hy k
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx k)) (mul_nonneg hb (hy k).le)

/-- The strictly positive orthant `strictPosOrthant n` is nonempty. -/
theorem strictPosOrthant_nonempty (n : ℕ) : (strictPosOrthant n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ one_pos⟩

/-- The topological interior of `posOrthant n` is `strictPosOrthant n`. -/
theorem interior_posOrthant (n : ℕ) : interior (posOrthant n) = strictPosOrthant n := by
  have hEq : posOrthant n =
      ⋂ k : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) ⁻¹' Set.Ici 0 := by
    ext y
    simp
  rw [hEq, interior_iInter_of_finite]
  ext y
  rw [Set.mem_iInter, mem_strictPosOrthant_iff]
  refine forall_congr' fun k ↦ ?_
  have hint :=
    (PiLp.isOpenMap_apply 2 (fun _ : Fin n ↦ ℝ) k).preimage_interior_eq_interior_preimage
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k) (Set.Ici (0 : ℝ))
  rw [← hint, interior_Ici, Set.mem_preimage, Set.mem_Ioi]

/-- Evaluation vector `(f 0 x, ..., f (n - 1) x)` in `EuclideanSpace ℝ (Fin n)` of a finite family
of real-valued functionals at `x : α`. -/
def evalVec {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) (x : α) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ f k x)

/-- Definitional unfolding of `evalVec`. -/
theorem evalVec_def {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) (x : α) :
    evalVec f x = WithLp.toLp 2 (fun k ↦ f k x) :=
  rfl

/-- Coordinatewise evaluation of `evalVec`. -/
@[simp, grind =]
theorem evalVec_apply {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) (x : α) (k : Fin n) :
    evalVec f x k = f k x :=
  rfl

/-- Giannessi image set `Set.range (evalVec f)` of a finite family of functionals `f`. -/
def imageSet {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range (evalVec f)

/-- Definitional unfolding of `imageSet`. -/
theorem imageSet_def {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) :
    imageSet f = Set.range (evalVec f) :=
  rfl

/-- Membership in `imageSet f` means `y = evalVec f x` for some `x : α`. -/
@[simp, grind =]
theorem mem_imageSet_iff {α : Type*} {n : ℕ} {f : Fin n → α → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ imageSet f ↔ ∃ x : α, evalVec f x = y :=
  Iff.rfl

/-- Generalized image set `imageSet f + interior (posOrthant n)` (Minkowski sum with the strictly
positive orthant). -/
def generalizedImageSet {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  imageSet f + interior (posOrthant n)

/-- Definitional unfolding of `generalizedImageSet`. -/
theorem generalizedImageSet_def {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) :
    generalizedImageSet f = imageSet f + interior (posOrthant n) :=
  rfl

/-- A vector `y` belongs to `generalizedImageSet f` if and only if there exists `x : α` with
`f k x < y k` for every coordinate `k`. -/
@[simp, grind =]
theorem mem_generalizedImageSet_iff {α : Type*} {n : ℕ} {f : Fin n → α → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ generalizedImageSet f ↔ ∃ x : α, ∀ k : Fin n, f k x < y k := by
  rw [generalizedImageSet_def, interior_posOrthant, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, v, hv, rfl⟩
    exact ⟨x, fun k ↦ by simpa [PiLp.add_apply] using hv k⟩
  · rintro ⟨x, hx⟩
    refine ⟨evalVec f x, ⟨x, rfl⟩, y - evalVec f x, ?_, add_sub_cancel _ _⟩
    intro k
    simpa [PiLp.sub_apply, sub_pos] using hx k

/-- The generalized image set `generalizedImageSet f` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_generalizedImageSet {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) :
    IsOpen (generalizedImageSet f) := by
  rw [generalizedImageSet_def]
  exact isOpen_interior.add_left

/-- On a nonempty domain `α`, `generalizedImageSet f` is nonempty. -/
theorem generalizedImageSet_nonempty {α : Type*} [Nonempty α] {n : ℕ} (f : Fin n → α → ℝ) :
    (generalizedImageSet f).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty α›
  refine ⟨evalVec f x + WithLp.toLp 2 (fun _ ↦ 1), ?_⟩
  rw [mem_generalizedImageSet_iff]
  exact ⟨x, fun k ↦ by simp⟩

/-- On a nonempty domain `α`, the affine span of `generalizedImageSet f` is the whole space `⊤`. -/
theorem affineSpan_generalizedImageSet {α : Type*} [Nonempty α] {n : ℕ} (f : Fin n → α → ℝ) :
    affineSpan ℝ (generalizedImageSet f) = ⊤ :=
  (isOpen_generalizedImageSet f).affineSpan_eq_top (generalizedImageSet_nonempty f)

end GeneralizedImageSet

/-! ### General QCQP problems in Hilbert spaces -/

/-- A quadratically constrained quadratic programming (QCQP) problem on a real Hilbert space `H`
with `m` inequality constraints `f_k(x) ≤ 0`. -/
@[ext]
structure QCQPProblem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (m : ℕ) where
  /-- Self-adjoint operator defining the quadratic term of the objective functional. -/
  quadObj : selfAdjoint (H →L[ℝ] H)
  /-- Vector defining the linear term of the objective functional. -/
  linObj : H
  /-- Constant term of the objective functional. -/
  constObj : ℝ
  /-- Family of self-adjoint operators defining the quadratic terms of the constraints. -/
  quadConstr : Fin m → selfAdjoint (H →L[ℝ] H)
  /-- Family of vectors defining the linear terms of the constraints. -/
  linConstr : Fin m → H
  /-- Family of constant terms of the constraints. -/
  constConstr : Fin m → ℝ

namespace QCQPProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Objective functional `J(x) = ⟪x, A_J x⟫_ℝ + 2 * ⟪b_J, x⟫_ℝ + c_J` of a QCQP problem. -/
def objective (P : QCQPProblem H m) (x : H) : ℝ :=
  quadFunctional (P.quadObj : H →L[ℝ] H) P.linObj P.constObj x

/-- Definitional unfolding of `QCQPProblem.objective`. -/
theorem objective_def (P : QCQPProblem H m) :
    P.objective = quadFunctional (P.quadObj : H →L[ℝ] H) P.linObj P.constObj :=
  rfl

/-- Pointwise evaluation of `QCQPProblem.objective`. -/
@[simp, grind =]
theorem objective_apply (P : QCQPProblem H m) (x : H) :
    P.objective x = ⟪x, (P.quadObj : H →L[ℝ] H) x⟫_ℝ + 2 * ⟪P.linObj, x⟫_ℝ + P.constObj :=
  rfl

/-- `HasGradientAt` for the objective functional `P.objective` at `x`. -/
theorem hasGradientAt_objective (P : QCQPProblem H m) (x : H) :
    HasGradientAt P.objective ((2 : ℝ) • (P.quadObj : H →L[ℝ] H) x + (2 : ℝ) • P.linObj) x :=
  hasGradientAt_quadFunctional_of_isSelfAdjoint
    (selfAdjoint.isSelfAdjoint (x := P.quadObj)) P.linObj P.constObj x

/-- Gradient of `P.objective` at `x`. -/
@[simp]
theorem gradient_objective (P : QCQPProblem H m) (x : H) :
    gradient P.objective x = (2 : ℝ) • (P.quadObj : H →L[ℝ] H) x + (2 : ℝ) • P.linObj :=
  (P.hasGradientAt_objective x).gradient

/-- Fréchet differentiability of `P.objective`. -/
theorem differentiable_objective (P : QCQPProblem H m) : Differentiable ℝ P.objective :=
  differentiable_quadFunctional (P.quadObj : H →L[ℝ] H) P.linObj P.constObj

/-- Convexity of `P.objective` on `Set.univ` is equivalent to `IsNonnegQuadForm` of `P.quadObj`. -/
theorem convexOn_univ_objective_iff (P : QCQPProblem H m) :
    ConvexOn ℝ Set.univ P.objective ↔ IsNonnegQuadForm (P.quadObj : H →L[ℝ] H) :=
  convexOn_univ_quadFunctional_iff
    (selfAdjoint.isSelfAdjoint (x := P.quadObj)) P.linObj P.constObj

/-- The `k`-th constraint functional `f_k(x) = ⟪x, A_k x⟫_ℝ + 2 * ⟪b_k, x⟫_ℝ + c_k`. -/
def constraint (P : QCQPProblem H m) (k : Fin m) (x : H) : ℝ :=
  quadFunctional (P.quadConstr k : H →L[ℝ] H) (P.linConstr k) (P.constConstr k) x

/-- Definitional unfolding of `QCQPProblem.constraint`. -/
theorem constraint_def (P : QCQPProblem H m) (k : Fin m) :
    P.constraint k =
      quadFunctional (P.quadConstr k : H →L[ℝ] H) (P.linConstr k) (P.constConstr k) :=
  rfl

/-- Pointwise evaluation of `QCQPProblem.constraint`. -/
@[simp, grind =]
theorem constraint_apply (P : QCQPProblem H m) (k : Fin m) (x : H) :
    P.constraint k x =
      ⟪x, (P.quadConstr k : H →L[ℝ] H) x⟫_ℝ + 2 * ⟪P.linConstr k, x⟫_ℝ + P.constConstr k :=
  rfl

/-- `HasGradientAt` for the `k`-th constraint functional `P.constraint k` at `x`. -/
theorem hasGradientAt_constraint (P : QCQPProblem H m) (k : Fin m) (x : H) :
    HasGradientAt (P.constraint k)
      ((2 : ℝ) • (P.quadConstr k : H →L[ℝ] H) x + (2 : ℝ) • P.linConstr k) x :=
  hasGradientAt_quadFunctional_of_isSelfAdjoint
    (selfAdjoint.isSelfAdjoint (x := P.quadConstr k)) (P.linConstr k) (P.constConstr k) x

/-- Gradient of `P.constraint k` at `x`. -/
@[simp]
theorem gradient_constraint (P : QCQPProblem H m) (k : Fin m) (x : H) :
    gradient (P.constraint k) x =
      (2 : ℝ) • (P.quadConstr k : H →L[ℝ] H) x + (2 : ℝ) • P.linConstr k :=
  (P.hasGradientAt_constraint k x).gradient

/-- Fréchet differentiability of `P.constraint k`. -/
theorem differentiable_constraint (P : QCQPProblem H m) (k : Fin m) :
    Differentiable ℝ (P.constraint k) :=
  differentiable_quadFunctional (P.quadConstr k : H →L[ℝ] H) (P.linConstr k) (P.constConstr k)

/-- Convexity of `P.constraint k` on `Set.univ` is equivalent to `IsNonnegQuadForm` of
`P.quadConstr k`. -/
theorem convexOn_univ_constraint_iff (P : QCQPProblem H m) (k : Fin m) :
    ConvexOn ℝ Set.univ (P.constraint k) ↔ IsNonnegQuadForm (P.quadConstr k : H →L[ℝ] H) :=
  convexOn_univ_quadFunctional_iff
    (selfAdjoint.isSelfAdjoint (x := P.quadConstr k)) (P.linConstr k) (P.constConstr k)

/-- Feasible set `{x : H | ∀ k, P.constraint k x ≤ 0}` of a QCQP problem. -/
def feasibleSet (P : QCQPProblem H m) : Set H :=
  {x : H | ∀ k : Fin m, P.constraint k x ≤ 0}

/-- Definitional unfolding of `QCQPProblem.feasibleSet`. -/
theorem feasibleSet_def (P : QCQPProblem H m) :
    P.feasibleSet = {x : H | ∀ k : Fin m, P.constraint k x ≤ 0} :=
  rfl

/-- Feasibility predicate `∀ k : Fin m, P.constraint k x ≤ 0` for a point `x : H`. -/
def IsFeasible (P : QCQPProblem H m) (x : H) : Prop :=
  ∀ k : Fin m, P.constraint k x ≤ 0

/-- Definitional unfolding of `QCQPProblem.IsFeasible`. -/
theorem isFeasible_def (P : QCQPProblem H m) (x : H) :
    P.IsFeasible x = ∀ k : Fin m, P.constraint k x ≤ 0 :=
  rfl

/-- Characterization of `QCQPProblem.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (P : QCQPProblem H m) {x : H} :
    P.IsFeasible x ↔ ∀ k : Fin m, P.constraint k x ≤ 0 :=
  Iff.rfl

/-- Membership in `P.feasibleSet` is equivalent to `P.IsFeasible`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : QCQPProblem H m) {x : H} :
    x ∈ P.feasibleSet ↔ ∀ k : Fin m, P.constraint k x ≤ 0 :=
  Iff.rfl

/-- Global optimality of `xStar` for `P`: `xStar` is feasible and minimizes `P.objective` over all
feasible points. -/
def IsGlobalMin (P : QCQPProblem H m) (xStar : H) : Prop :=
  P.IsFeasible xStar ∧ ∀ x : H, P.IsFeasible x → P.objective xStar ≤ P.objective x

/-- Definitional unfolding of `QCQPProblem.IsGlobalMin`. -/
theorem isGlobalMin_def (P : QCQPProblem H m) (xStar : H) :
    P.IsGlobalMin xStar =
      (P.IsFeasible xStar ∧ ∀ x : H, P.IsFeasible x → P.objective xStar ≤ P.objective x) :=
  rfl

/-- Characterization of `QCQPProblem.IsGlobalMin`. -/
@[simp, grind =]
theorem isGlobalMin_iff (P : QCQPProblem H m) {xStar : H} :
    P.IsGlobalMin xStar ↔
      P.IsFeasible xStar ∧ ∀ x : H, P.IsFeasible x → P.objective xStar ≤ P.objective x :=
  Iff.rfl

/-- Collection `(J(·) - J(xStar), f_1, ..., f_m)` of `m + 1` quadratic functionals centered at a
reference point `xStar`. -/
def shiftedCollection (P : QCQPProblem H m) (xStar : H) : Fin (m + 1) → H → ℝ :=
  Fin.cases (fun x ↦ P.objective x - P.objective xStar) P.constraint

/-- Definitional unfolding of `QCQPProblem.shiftedCollection`. -/
theorem shiftedCollection_def (P : QCQPProblem H m) (xStar : H) :
    P.shiftedCollection xStar =
      Fin.cases (fun x ↦ P.objective x - P.objective xStar) P.constraint :=
  rfl

/-- At index `0`, `P.shiftedCollection xStar` evaluates to `P.objective x - P.objective xStar`. -/
@[simp, grind =]
theorem shiftedCollection_zero (P : QCQPProblem H m) (xStar x : H) :
    P.shiftedCollection xStar 0 x = P.objective x - P.objective xStar :=
  rfl

/-- At index `k.succ`, `P.shiftedCollection xStar` evaluates to `P.constraint k x`. -/
@[simp, grind =]
theorem shiftedCollection_succ (P : QCQPProblem H m) (xStar : H) (k : Fin m) (x : H) :
    P.shiftedCollection xStar k.succ x = P.constraint k x :=
  rfl

/-- Expresses `P.shiftedCollection xStar 0` as a `quadFunctional` with shifted constant term. -/
theorem shiftedCollection_zero_eq_quadFunctional (P : QCQPProblem H m) (xStar : H) :
    P.shiftedCollection xStar 0 =
      quadFunctional (P.quadObj : H →L[ℝ] H) P.linObj (P.constObj - P.objective xStar) := by
  ext x
  rw [shiftedCollection_zero, quadFunctional_apply, P.objective_apply x]
  ring

/-- Generalized image set `Ω₀(xStar)` associated with `P.shiftedCollection xStar`. -/
def omega0 (P : QCQPProblem H m) (xStar : H) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  generalizedImageSet (P.shiftedCollection xStar)

/-- Definitional unfolding of `QCQPProblem.omega0`. -/
theorem omega0_def (P : QCQPProblem H m) (xStar : H) :
    P.omega0 xStar = generalizedImageSet (P.shiftedCollection xStar) :=
  rfl

/-- Membership in `P.omega0 xStar` in terms of `P.shiftedCollection xStar`. -/
@[simp, grind =]
theorem mem_omega0_iff (P : QCQPProblem H m) {xStar : H}
    {y : EuclideanSpace ℝ (Fin (m + 1))} :
    y ∈ P.omega0 xStar ↔ ∃ x : H, ∀ k : Fin (m + 1), P.shiftedCollection xStar k x < y k :=
  mem_generalizedImageSet_iff

/-- Membership in `P.omega0 xStar` decomposed into index `0` and constraint indices `k.succ`. -/
theorem mem_omega0_iff_zero_succ (P : QCQPProblem H m) {xStar : H}
    {y : EuclideanSpace ℝ (Fin (m + 1))} :
    y ∈ P.omega0 xStar ↔
      ∃ x : H, P.objective x - P.objective xStar < y 0 ∧ ∀ k : Fin m, P.constraint k x < y k.succ :=
  (P.mem_omega0_iff).trans <| exists_congr fun _ ↦ Fin.forall_fin_succ

/-- The generalized image set `P.omega0 xStar` is open. -/
theorem isOpen_omega0 (P : QCQPProblem H m) (xStar : H) : IsOpen (P.omega0 xStar) :=
  isOpen_generalizedImageSet (P.shiftedCollection xStar)

/-- The generalized image set `P.omega0 xStar` is nonempty. -/
theorem omega0_nonempty (P : QCQPProblem H m) (xStar : H) : (P.omega0 xStar).Nonempty :=
  generalizedImageSet_nonempty (P.shiftedCollection xStar)

/-- Standing preliminary assumption: `P` admits a global minimizer and a nonzero nonnegative
multiplier `γ` making `A_J + ∑ k, γ_k • A_k` a nonnegative quadratic form. -/
def PreliminaryAssumption (P : QCQPProblem H m) : Prop :=
  (∃ xStar : H, P.IsGlobalMin xStar) ∧
    ∃ γ : EuclideanSpace ℝ (Fin m),
      γ ∈ posOrthant m \ {0} ∧
        IsNonnegQuadForm ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))

/-- Definitional unfolding of `QCQPProblem.PreliminaryAssumption`. -/
theorem preliminaryAssumption_def (P : QCQPProblem H m) :
    P.PreliminaryAssumption =
      ((∃ xStar : H, P.IsGlobalMin xStar) ∧
        ∃ γ : EuclideanSpace ℝ (Fin m),
          γ ∈ posOrthant m \ {0} ∧
            IsNonnegQuadForm
              ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))) :=
  rfl

/-- Characterization of `QCQPProblem.PreliminaryAssumption`. -/
@[simp, grind =]
theorem preliminaryAssumption_iff (P : QCQPProblem H m) :
    P.PreliminaryAssumption ↔
      (∃ xStar : H, P.IsGlobalMin xStar) ∧
        ∃ γ : EuclideanSpace ℝ (Fin m),
          γ ∈ posOrthant m \ {0} ∧
            IsNonnegQuadForm
              ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
  Iff.rfl

/-- Slater strict feasibility condition: there exists `x₀ : H` with `P.constraint k x₀ < 0` for
every `k : Fin m`. -/
def HasSlaterPoint (P : QCQPProblem H m) : Prop :=
  ∃ x₀ : H, ∀ k : Fin m, P.constraint k x₀ < 0

/-- Definitional unfolding of `QCQPProblem.HasSlaterPoint`. -/
theorem hasSlaterPoint_def (P : QCQPProblem H m) :
    P.HasSlaterPoint = ∃ x₀ : H, ∀ k : Fin m, P.constraint k x₀ < 0 :=
  rfl

/-- Characterization of `QCQPProblem.HasSlaterPoint`. -/
@[simp, grind =]
theorem hasSlaterPoint_iff (P : QCQPProblem H m) :
    P.HasSlaterPoint ↔ ∃ x₀ : H, ∀ k : Fin m, P.constraint k x₀ < 0 :=
  Iff.rfl

/-- Standard Lagrangian `L(x, γ) = J(x) + ∑ k, γ_k * f_k(x)` of a QCQP problem. -/
def lagrangian (P : QCQPProblem H m) (x : H) (γ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.objective x + ∑ k : Fin m, γ k * P.constraint k x

/-- Definitional unfolding of `QCQPProblem.lagrangian`. -/
theorem lagrangian_def (P : QCQPProblem H m) (x : H) (γ : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x γ = P.objective x + ∑ k : Fin m, γ k * P.constraint k x :=
  rfl

/-- Pointwise evaluation of `QCQPProblem.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (P : QCQPProblem H m) (x : H) (γ : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x γ = P.objective x + ∑ k : Fin m, γ k * P.constraint k x :=
  rfl

/-- Rewrites `x ↦ P.lagrangian x γ` as a single `quadFunctional` with combined operator, linear,
and constant data. -/
theorem lagrangian_eq_quadFunctional (P : QCQPProblem H m) (γ : EuclideanSpace ℝ (Fin m)) :
    (fun x ↦ P.lagrangian x γ) =
      quadFunctional
        ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))
        (P.linObj + ∑ k : Fin m, γ k • P.linConstr k)
        (P.constObj + ∑ k : Fin m, γ k * P.constConstr k) := by
  ext x
  rw [lagrangian_apply, objective_def, quadFunctional_add, quadFunctional_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [constraint_def, quadFunctional_smul]

/-- `HasGradientAt` for `x ↦ P.lagrangian x γ` at `x`. -/
theorem hasGradientAt_lagrangian (P : QCQPProblem H m) (γ : EuclideanSpace ℝ (Fin m)) (x : H) :
    HasGradientAt (fun y ↦ P.lagrangian y γ)
      ((2 : ℝ) • ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) x +
        (2 : ℝ) • (P.linObj + ∑ k : Fin m, γ k • P.linConstr k)) x := by
  rw [P.lagrangian_eq_quadFunctional γ]
  have hSA : IsSelfAdjoint
      ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
    (selfAdjoint.isSelfAdjoint (x := P.quadObj)).add <|
      AddSubgroup.sum_mem (selfAdjoint (H →L[ℝ] H)) fun k _ ↦
        (IsSelfAdjoint.all (γ k)).smul (selfAdjoint.isSelfAdjoint (x := P.quadConstr k))
  exact hasGradientAt_quadFunctional_of_isSelfAdjoint hSA _ _ x

/-- Gradient of `x ↦ P.lagrangian x γ` at `x`. -/
theorem gradient_lagrangian (P : QCQPProblem H m) (γ : EuclideanSpace ℝ (Fin m)) (x : H) :
    gradient (fun y ↦ P.lagrangian y γ) x =
      (2 : ℝ) • ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) x +
        (2 : ℝ) • (P.linObj + ∑ k : Fin m, γ k • P.linConstr k) :=
  (P.hasGradientAt_lagrangian γ x).gradient

/-- Convexity of `x ↦ P.lagrangian x γ` on `Set.univ` is equivalent to `IsNonnegQuadForm` of the
combined operator `A_J + ∑ k, γ_k • A_k`. -/
theorem convexOn_univ_lagrangian_iff (P : QCQPProblem H m) (γ : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun x ↦ P.lagrangian x γ) ↔
      IsNonnegQuadForm
        ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) := by
  rw [P.lagrangian_eq_quadFunctional γ]
  have hSA : IsSelfAdjoint
      ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
    (selfAdjoint.isSelfAdjoint (x := P.quadObj)).add <|
      AddSubgroup.sum_mem (selfAdjoint (H →L[ℝ] H)) fun k _ ↦
        (IsSelfAdjoint.all (γ k)).smul (selfAdjoint.isSelfAdjoint (x := P.quadConstr k))
  exact convexOn_univ_quadFunctional_iff hSA _ _

/-- Fritz-John Lagrangian `L̃(x, γ₀, γ) = γ₀ * J(x) + ∑ k, γ_k * f_k(x)` of a QCQP problem. -/
def fritzJohnLagrangian (P : QCQPProblem H m) (x : H) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  γ₀ * P.objective x + ∑ k : Fin m, γ k * P.constraint k x

/-- Definitional unfolding of `QCQPProblem.fritzJohnLagrangian`. -/
theorem fritzJohnLagrangian_def (P : QCQPProblem H m) (x : H) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) :
    P.fritzJohnLagrangian x γ₀ γ = γ₀ * P.objective x + ∑ k : Fin m, γ k * P.constraint k x :=
  rfl

/-- Pointwise evaluation of `QCQPProblem.fritzJohnLagrangian`. -/
@[simp, grind =]
theorem fritzJohnLagrangian_apply (P : QCQPProblem H m) (x : H) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) :
    P.fritzJohnLagrangian x γ₀ γ = γ₀ * P.objective x + ∑ k : Fin m, γ k * P.constraint k x :=
  rfl

/-- At `γ₀ = 1`, `P.fritzJohnLagrangian` coincides with `P.lagrangian`. -/
theorem fritzJohnLagrangian_one (P : QCQPProblem H m) (x : H) (γ : EuclideanSpace ℝ (Fin m)) :
    P.fritzJohnLagrangian x 1 γ = P.lagrangian x γ := by
  simp [fritzJohnLagrangian_apply, lagrangian_apply]

/-- Rewrites `x ↦ P.fritzJohnLagrangian x γ₀ γ` as a single `quadFunctional`. -/
theorem fritzJohnLagrangian_eq_quadFunctional (P : QCQPProblem H m) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) :
    (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) =
      quadFunctional
        (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))
        (γ₀ • P.linObj + ∑ k : Fin m, γ k • P.linConstr k)
        (γ₀ * P.constObj + ∑ k : Fin m, γ k * P.constConstr k) := by
  ext x
  rw [fritzJohnLagrangian_apply, objective_def, quadFunctional_add, quadFunctional_smul,
    quadFunctional_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [constraint_def, quadFunctional_smul]

/-- `HasGradientAt` for `x ↦ P.fritzJohnLagrangian x γ₀ γ` at `x`. -/
theorem hasGradientAt_fritzJohnLagrangian (P : QCQPProblem H m) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) (x : H) :
    HasGradientAt (fun y ↦ P.fritzJohnLagrangian y γ₀ γ)
      ((2 : ℝ) •
          (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) x +
        (2 : ℝ) • (γ₀ • P.linObj + ∑ k : Fin m, γ k • P.linConstr k)) x := by
  rw [P.fritzJohnLagrangian_eq_quadFunctional γ₀ γ]
  have hSA : IsSelfAdjoint
      (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
    ((IsSelfAdjoint.all γ₀).smul (selfAdjoint.isSelfAdjoint (x := P.quadObj))).add <|
      AddSubgroup.sum_mem (selfAdjoint (H →L[ℝ] H)) fun k _ ↦
        (IsSelfAdjoint.all (γ k)).smul (selfAdjoint.isSelfAdjoint (x := P.quadConstr k))
  exact hasGradientAt_quadFunctional_of_isSelfAdjoint hSA _ _ x

/-- Gradient of `x ↦ P.fritzJohnLagrangian x γ₀ γ` at `x`. -/
theorem gradient_fritzJohnLagrangian (P : QCQPProblem H m) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) (x : H) :
    gradient (fun y ↦ P.fritzJohnLagrangian y γ₀ γ) x =
      (2 : ℝ) •
          (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) x +
        (2 : ℝ) • (γ₀ • P.linObj + ∑ k : Fin m, γ k • P.linConstr k) :=
  (P.hasGradientAt_fritzJohnLagrangian γ₀ γ x).gradient

/-- Convexity of `x ↦ P.fritzJohnLagrangian x γ₀ γ` on `Set.univ` is equivalent to
`IsNonnegQuadForm` of `γ₀ • A_J + ∑ k, γ_k • A_k`. -/
theorem convexOn_univ_fritzJohnLagrangian_iff (P : QCQPProblem H m) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) ↔
      IsNonnegQuadForm
        (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) := by
  rw [P.fritzJohnLagrangian_eq_quadFunctional γ₀ γ]
  have hSA : IsSelfAdjoint
      (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
    ((IsSelfAdjoint.all γ₀).smul (selfAdjoint.isSelfAdjoint (x := P.quadObj))).add <|
      AddSubgroup.sum_mem (selfAdjoint (H →L[ℝ] H)) fun k _ ↦
        (IsSelfAdjoint.all (γ k)).smul (selfAdjoint.isSelfAdjoint (x := P.quadConstr k))
  exact convexOn_univ_quadFunctional_iff hSA _ _

/-- Fritz-John multiplier conditions at `xStar` with objective multiplier `γ₀` and constraint
multipliers `γ`: nonnegativity, nontriviality `(γ₀, γ) ≠ 0`, stationarity, complementarity, and
second-order nonnegativity of `γ₀ • A_J + ∑ k, γ_k • A_k`. -/
def IsFritzJohnMultiplier (P : QCQPProblem H m) (xStar : H) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) : Prop :=
  0 ≤ γ₀ ∧ (∀ k : Fin m, 0 ≤ γ k) ∧ (γ₀ ≠ 0 ∨ γ ≠ 0) ∧
    gradient (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) xStar = 0 ∧
    (∀ k : Fin m, γ k * P.constraint k xStar = 0) ∧
    IsNonnegQuadForm
      (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))

/-- Definitional unfolding of `QCQPProblem.IsFritzJohnMultiplier`. -/
theorem isFritzJohnMultiplier_def (P : QCQPProblem H m) (xStar : H) (γ₀ : ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) :
    P.IsFritzJohnMultiplier xStar γ₀ γ =
      (0 ≤ γ₀ ∧ (∀ k : Fin m, 0 ≤ γ k) ∧ (γ₀ ≠ 0 ∨ γ ≠ 0) ∧
        gradient (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) xStar = 0 ∧
        (∀ k : Fin m, γ k * P.constraint k xStar = 0) ∧
        IsNonnegQuadForm
          (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))) :=
  rfl

/-- Characterization of `QCQPProblem.IsFritzJohnMultiplier`. -/
@[simp, grind =]
theorem isFritzJohnMultiplier_iff (P : QCQPProblem H m) {xStar : H} {γ₀ : ℝ}
    {γ : EuclideanSpace ℝ (Fin m)} :
    P.IsFritzJohnMultiplier xStar γ₀ γ ↔
      0 ≤ γ₀ ∧ (∀ k : Fin m, 0 ≤ γ k) ∧ (γ₀ ≠ 0 ∨ γ ≠ 0) ∧
        gradient (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) xStar = 0 ∧
        (∀ k : Fin m, γ k * P.constraint k xStar = 0) ∧
        IsNonnegQuadForm
          (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
  Iff.rfl

/-- `xStar` satisfies the Fritz-John conditions for `P` if there exist multipliers `(γ₀, γ)`
satisfying `P.IsFritzJohnMultiplier xStar γ₀ γ`. -/
def IsFritzJohnPoint (P : QCQPProblem H m) (xStar : H) : Prop :=
  ∃ (γ₀ : ℝ) (γ : EuclideanSpace ℝ (Fin m)), P.IsFritzJohnMultiplier xStar γ₀ γ

/-- Definitional unfolding of `QCQPProblem.IsFritzJohnPoint`. -/
theorem isFritzJohnPoint_def (P : QCQPProblem H m) (xStar : H) :
    P.IsFritzJohnPoint xStar =
      ∃ (γ₀ : ℝ) (γ : EuclideanSpace ℝ (Fin m)), P.IsFritzJohnMultiplier xStar γ₀ γ :=
  rfl

/-- Characterization of `QCQPProblem.IsFritzJohnPoint`. -/
@[simp, grind =]
theorem isFritzJohnPoint_iff (P : QCQPProblem H m) {xStar : H} :
    P.IsFritzJohnPoint xStar ↔
      ∃ (γ₀ : ℝ) (γ : EuclideanSpace ℝ (Fin m)), P.IsFritzJohnMultiplier xStar γ₀ γ :=
  Iff.rfl

/-- KKT multiplier conditions at `xStar` with multiplier vector `γ`: nonnegativity of `γ`,
stationarity of the Lagrangian, complementarity, and nonnegativity of the quadratic form
`A_J + ∑ k, γ_k • A_k`. -/
def IsKKTMultiplier (P : QCQPProblem H m) (xStar : H) (γ : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin m, 0 ≤ γ k) ∧
    gradient (fun x ↦ P.lagrangian x γ) xStar = 0 ∧
    (∀ k : Fin m, γ k * P.constraint k xStar = 0) ∧
    IsNonnegQuadForm ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))

/-- Definitional unfolding of `QCQPProblem.IsKKTMultiplier`. -/
theorem isKKTMultiplier_def (P : QCQPProblem H m) (xStar : H) (γ : EuclideanSpace ℝ (Fin m)) :
    P.IsKKTMultiplier xStar γ =
      ((∀ k : Fin m, 0 ≤ γ k) ∧
        gradient (fun x ↦ P.lagrangian x γ) xStar = 0 ∧
        (∀ k : Fin m, γ k * P.constraint k xStar = 0) ∧
        IsNonnegQuadForm
          ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H))) :=
  rfl

/-- Characterization of `QCQPProblem.IsKKTMultiplier`. -/
@[simp, grind =]
theorem isKKTMultiplier_iff (P : QCQPProblem H m) {xStar : H} {γ : EuclideanSpace ℝ (Fin m)} :
    P.IsKKTMultiplier xStar γ ↔
      (∀ k : Fin m, 0 ≤ γ k) ∧
        gradient (fun x ↦ P.lagrangian x γ) xStar = 0 ∧
        (∀ k : Fin m, γ k * P.constraint k xStar = 0) ∧
        IsNonnegQuadForm
          ((P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) :=
  Iff.rfl

/-- `xStar` satisfies the KKT conditions for `P` if there exists `γ` satisfying
`P.IsKKTMultiplier xStar γ`. -/
def IsKKTPoint (P : QCQPProblem H m) (xStar : H) : Prop :=
  ∃ γ : EuclideanSpace ℝ (Fin m), P.IsKKTMultiplier xStar γ

/-- Definitional unfolding of `QCQPProblem.IsKKTPoint`. -/
theorem isKKTPoint_def (P : QCQPProblem H m) (xStar : H) :
    P.IsKKTPoint xStar = ∃ γ : EuclideanSpace ℝ (Fin m), P.IsKKTMultiplier xStar γ :=
  rfl

/-- Characterization of `QCQPProblem.IsKKTPoint`. -/
@[simp, grind =]
theorem isKKTPoint_iff (P : QCQPProblem H m) {xStar : H} :
    P.IsKKTPoint xStar ↔ ∃ γ : EuclideanSpace ℝ (Fin m), P.IsKKTMultiplier xStar γ :=
  Iff.rfl

end QCQPProblem

/-! ### Scalar and weighted-scalar QCQP problems -/

/-- A scalar QCQP problem `(S-QCQP)` on a real Hilbert space `H`, where the quadratic operators are
scalar multiples `a_J • I` and `a_k • I` of the identity operator. -/
@[ext]
structure ScalarQCQPProblem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (m : ℕ) where
  /-- Scalar coefficient of `‖x‖ ^ 2` in the objective functional. -/
  quadCoeffObj : ℝ
  /-- Vector defining the linear term of the objective functional. -/
  linObj : H
  /-- Constant term of the objective functional. -/
  constObj : ℝ
  /-- Family of scalar coefficients of `‖x‖ ^ 2` in the constraints. -/
  quadCoeffConstr : Fin m → ℝ
  /-- Family of vectors defining the linear terms of the constraints. -/
  linConstr : Fin m → H
  /-- Family of constant terms of the constraints. -/
  constConstr : Fin m → ℝ

namespace ScalarQCQPProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Canonical embedding of a `ScalarQCQPProblem` as a general `QCQPProblem` with operators
`a_J • 1` and `a_k • 1`. -/
def toQCQP (S : ScalarQCQPProblem H m) : QCQPProblem H m where
  quadObj := S.quadCoeffObj • (1 : selfAdjoint (H →L[ℝ] H))
  linObj := S.linObj
  constObj := S.constObj
  quadConstr := fun k ↦ S.quadCoeffConstr k • (1 : selfAdjoint (H →L[ℝ] H))
  linConstr := S.linConstr
  constConstr := S.constConstr

@[simp] theorem toQCQP_quadObj (S : ScalarQCQPProblem H m) :
    S.toQCQP.quadObj = S.quadCoeffObj • (1 : selfAdjoint (H →L[ℝ] H)) := rfl

@[simp] theorem toQCQP_linObj (S : ScalarQCQPProblem H m) : S.toQCQP.linObj = S.linObj := rfl

@[simp] theorem toQCQP_constObj (S : ScalarQCQPProblem H m) : S.toQCQP.constObj = S.constObj := rfl

@[simp] theorem toQCQP_quadConstr (S : ScalarQCQPProblem H m) (k : Fin m) :
    S.toQCQP.quadConstr k = S.quadCoeffConstr k • (1 : selfAdjoint (H →L[ℝ] H)) := rfl

@[simp] theorem toQCQP_linConstr (S : ScalarQCQPProblem H m) (k : Fin m) :
    S.toQCQP.linConstr k = S.linConstr k := rfl

@[simp] theorem toQCQP_constConstr (S : ScalarQCQPProblem H m) (k : Fin m) :
    S.toQCQP.constConstr k = S.constConstr k := rfl

/-- Objective functional of `S.toQCQP` in scalar norm-squared form
`a_J * ‖x‖ ^ 2 + 2 * ⟪b_J, x⟫_ℝ + c_J`. -/
@[grind =]
theorem toQCQP_objective (S : ScalarQCQPProblem H m) (x : H) :
    S.toQCQP.objective x = S.quadCoeffObj * ‖x‖ ^ 2 + 2 * ⟪S.linObj, x⟫_ℝ + S.constObj := by
  rw [QCQPProblem.objective_apply]
  simp [smul_apply, inner_smul_right]

/-- Constraint functional `S.toQCQP.constraint k` in scalar norm-squared form
`a_k * ‖x‖ ^ 2 + 2 * ⟪b_k, x⟫_ℝ + c_k`. -/
@[grind =]
theorem toQCQP_constraint (S : ScalarQCQPProblem H m) (k : Fin m) (x : H) :
    S.toQCQP.constraint k x =
      S.quadCoeffConstr k * ‖x‖ ^ 2 + 2 * ⟪S.linConstr k, x⟫_ℝ + S.constConstr k := by
  rw [QCQPProblem.constraint_apply]
  simp [smul_apply, inner_smul_right]

/-- Explicit gradient of the Lagrangian `x ↦ S.toQCQP.lagrangian x γ` at `xStar`. -/
theorem gradient_toQCQP_lagrangian (S : ScalarQCQPProblem H m) (γ : EuclideanSpace ℝ (Fin m))
    (xStar : H) :
    gradient (fun x ↦ S.toQCQP.lagrangian x γ) xStar =
      (2 * S.quadCoeffObj) • xStar + (2 : ℝ) • S.linObj +
        ∑ k : Fin m, γ k • ((2 * S.quadCoeffConstr k) • xStar + (2 : ℝ) • S.linConstr k) := by
  rw [S.toQCQP.gradient_lagrangian γ xStar, toQCQP_quadObj, toQCQP_linObj]
  simp only [toQCQP_quadConstr, toQCQP_linConstr, selfAdjoint.val_smul, selfAdjoint.val_one,
    add_apply, sum_apply, smul_apply, one_apply_eq_self]
  rw [smul_add, smul_smul, smul_add, Finset.smul_sum, Finset.smul_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  module

/-- Combined `(m + 1)`-tuple `(b_J, b_1, ..., b_m)` of linear coefficient vectors of `S`. -/
def linearCoeffFamily (S : ScalarQCQPProblem H m) : Fin (m + 1) → H :=
  Fin.cases S.linObj S.linConstr

/-- Definitional unfolding of `ScalarQCQPProblem.linearCoeffFamily`. -/
theorem linearCoeffFamily_def (S : ScalarQCQPProblem H m) :
    S.linearCoeffFamily = Fin.cases S.linObj S.linConstr :=
  rfl

/-- At index `0`, `S.linearCoeffFamily` is `S.linObj`. -/
@[simp, grind =]
theorem linearCoeffFamily_zero (S : ScalarQCQPProblem H m) :
    S.linearCoeffFamily 0 = S.linObj :=
  rfl

/-- At index `k.succ`, `S.linearCoeffFamily` is `S.linConstr k`. -/
@[simp, grind =]
theorem linearCoeffFamily_succ (S : ScalarQCQPProblem H m) (k : Fin m) :
    S.linearCoeffFamily k.succ = S.linConstr k :=
  rfl

/-- Dimension and rank hypothesis ensuring convexity of `Ω₀` for scalar QCQP: either `H` is
infinite-dimensional, or `H` is finite-dimensional and the span of `(b_J, b_1, ..., b_m)` has
strictly smaller dimension than `H`. -/
def RankCondition (S : ScalarQCQPProblem H m) : Prop :=
  ¬ FiniteDimensional ℝ H ∨
    (FiniteDimensional ℝ H ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) < Module.finrank ℝ H)

/-- Definitional unfolding of `ScalarQCQPProblem.RankCondition`. -/
theorem rankCondition_def (S : ScalarQCQPProblem H m) :
    S.RankCondition =
      (¬ FiniteDimensional ℝ H ∨
        (FiniteDimensional ℝ H ∧
          Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) <
            Module.finrank ℝ H)) :=
  rfl

/-- Characterization of `ScalarQCQPProblem.RankCondition`. -/
@[simp, grind =]
theorem rankCondition_iff (S : ScalarQCQPProblem H m) :
    S.RankCondition ↔
      ¬ FiniteDimensional ℝ H ∨
        (FiniteDimensional ℝ H ∧
          Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) <
            Module.finrank ℝ H) :=
  Iff.rfl

/-- Explicit scalar KKT multiplier conditions at `xStar` with multiplier vector `γ` for a scalar
QCQP problem. -/
def IsScalarKKTMultiplier (S : ScalarQCQPProblem H m) (xStar : H)
    (γ : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin m, 0 ≤ γ k) ∧
    ((2 * S.quadCoeffObj) • xStar + (2 : ℝ) • S.linObj +
        ∑ k : Fin m, γ k • ((2 * S.quadCoeffConstr k) • xStar + (2 : ℝ) • S.linConstr k) = 0) ∧
    (∀ k : Fin m, γ k * S.toQCQP.constraint k xStar = 0) ∧
    0 ≤ S.quadCoeffObj + ∑ k : Fin m, γ k * S.quadCoeffConstr k

/-- Definitional unfolding of `ScalarQCQPProblem.IsScalarKKTMultiplier`. -/
theorem isScalarKKTMultiplier_def (S : ScalarQCQPProblem H m) (xStar : H)
    (γ : EuclideanSpace ℝ (Fin m)) :
    S.IsScalarKKTMultiplier xStar γ =
      ((∀ k : Fin m, 0 ≤ γ k) ∧
        ((2 * S.quadCoeffObj) • xStar + (2 : ℝ) • S.linObj +
            ∑ k : Fin m, γ k • ((2 * S.quadCoeffConstr k) • xStar + (2 : ℝ) • S.linConstr k) = 0) ∧
        (∀ k : Fin m, γ k * S.toQCQP.constraint k xStar = 0) ∧
        0 ≤ S.quadCoeffObj + ∑ k : Fin m, γ k * S.quadCoeffConstr k) :=
  rfl

/-- Characterization of `ScalarQCQPProblem.IsScalarKKTMultiplier`. -/
@[simp, grind =]
theorem isScalarKKTMultiplier_iff (S : ScalarQCQPProblem H m) {xStar : H}
    {γ : EuclideanSpace ℝ (Fin m)} :
    S.IsScalarKKTMultiplier xStar γ ↔
      (∀ k : Fin m, 0 ≤ γ k) ∧
        ((2 * S.quadCoeffObj) • xStar + (2 : ℝ) • S.linObj +
            ∑ k : Fin m, γ k • ((2 * S.quadCoeffConstr k) • xStar + (2 : ℝ) • S.linConstr k) = 0) ∧
        (∀ k : Fin m, γ k * S.toQCQP.constraint k xStar = 0) ∧
        0 ≤ S.quadCoeffObj + ∑ k : Fin m, γ k * S.quadCoeffConstr k :=
  Iff.rfl

/-- `xStar` satisfies the scalar KKT conditions for `S` if there exists `γ` satisfying
`S.IsScalarKKTMultiplier xStar γ`. -/
def IsScalarKKTPoint (S : ScalarQCQPProblem H m) (xStar : H) : Prop :=
  ∃ γ : EuclideanSpace ℝ (Fin m), S.IsScalarKKTMultiplier xStar γ

/-- Definitional unfolding of `ScalarQCQPProblem.IsScalarKKTPoint`. -/
theorem isScalarKKTPoint_def (S : ScalarQCQPProblem H m) (xStar : H) :
    S.IsScalarKKTPoint xStar = ∃ γ : EuclideanSpace ℝ (Fin m), S.IsScalarKKTMultiplier xStar γ :=
  rfl

/-- Characterization of `ScalarQCQPProblem.IsScalarKKTPoint`. -/
@[simp, grind =]
theorem isScalarKKTPoint_iff (S : ScalarQCQPProblem H m) {xStar : H} :
    S.IsScalarKKTPoint xStar ↔ ∃ γ : EuclideanSpace ℝ (Fin m), S.IsScalarKKTMultiplier xStar γ :=
  Iff.rfl

end ScalarQCQPProblem

/-- A weighted-scalar QCQP problem on a real Hilbert space `H`, where the quadratic operators are
scalar multiples `a_J • A` and `a_k • A` of a common self-adjoint operator `A = baseOp`. -/
@[ext]
structure WeightedScalarQCQPProblem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (m : ℕ) where
  /-- Common self-adjoint base operator `A` weighting all quadratic terms. -/
  baseOp : selfAdjoint (H →L[ℝ] H)
  /-- Scalar multiplier of `baseOp` in the objective functional. -/
  quadCoeffObj : ℝ
  /-- Vector defining the linear term of the objective functional. -/
  linObj : H
  /-- Constant term of the objective functional. -/
  constObj : ℝ
  /-- Family of scalar multipliers of `baseOp` in the constraints. -/
  quadCoeffConstr : Fin m → ℝ
  /-- Family of vectors defining the linear terms of the constraints. -/
  linConstr : Fin m → H
  /-- Family of constant terms of the constraints. -/
  constConstr : Fin m → ℝ

namespace WeightedScalarQCQPProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Canonical embedding of a `WeightedScalarQCQPProblem` as a general `QCQPProblem` with operators
`a_J • baseOp` and `a_k • baseOp`. -/
def toQCQP (W : WeightedScalarQCQPProblem H m) : QCQPProblem H m where
  quadObj := W.quadCoeffObj • W.baseOp
  linObj := W.linObj
  constObj := W.constObj
  quadConstr := fun k ↦ W.quadCoeffConstr k • W.baseOp
  linConstr := W.linConstr
  constConstr := W.constConstr

@[simp] theorem toQCQP_quadObj (W : WeightedScalarQCQPProblem H m) :
    W.toQCQP.quadObj = W.quadCoeffObj • W.baseOp := rfl

@[simp] theorem toQCQP_linObj (W : WeightedScalarQCQPProblem H m) :
    W.toQCQP.linObj = W.linObj := rfl

@[simp] theorem toQCQP_constObj (W : WeightedScalarQCQPProblem H m) :
    W.toQCQP.constObj = W.constObj := rfl

@[simp] theorem toQCQP_quadConstr (W : WeightedScalarQCQPProblem H m) (k : Fin m) :
    W.toQCQP.quadConstr k = W.quadCoeffConstr k • W.baseOp := rfl

@[simp] theorem toQCQP_linConstr (W : WeightedScalarQCQPProblem H m) (k : Fin m) :
    W.toQCQP.linConstr k = W.linConstr k := rfl

@[simp] theorem toQCQP_constConstr (W : WeightedScalarQCQPProblem H m) (k : Fin m) :
    W.toQCQP.constConstr k = W.constConstr k := rfl

/-- Objective functional of `W.toQCQP`:
`a_J * ⟪x, baseOp x⟫_ℝ + 2 * ⟪b_J, x⟫_ℝ + c_J`. -/
@[grind =]
theorem toQCQP_objective (W : WeightedScalarQCQPProblem H m) (x : H) :
    W.toQCQP.objective x =
      W.quadCoeffObj * ⟪x, (W.baseOp : H →L[ℝ] H) x⟫_ℝ + 2 * ⟪W.linObj, x⟫_ℝ + W.constObj := by
  rw [QCQPProblem.objective_apply]
  simp [smul_apply, inner_smul_right]

/-- Constraint functional `W.toQCQP.constraint k`:
`a_k * ⟪x, baseOp x⟫_ℝ + 2 * ⟪b_k, x⟫_ℝ + c_k`. -/
@[grind =]
theorem toQCQP_constraint (W : WeightedScalarQCQPProblem H m) (k : Fin m) (x : H) :
    W.toQCQP.constraint k x =
      W.quadCoeffConstr k * ⟪x, (W.baseOp : H →L[ℝ] H) x⟫_ℝ +
        2 * ⟪W.linConstr k, x⟫_ℝ + W.constConstr k := by
  rw [QCQPProblem.constraint_apply]
  simp [smul_apply, inner_smul_right]

/-- Objective functional of `W.toQCQP` in `normOp` form when `W.baseOp` has a nonnegative quadratic
form. -/
theorem toQCQP_objective_eq_normOp (W : WeightedScalarQCQPProblem H m)
    (hA : IsNonnegQuadForm (W.baseOp : H →L[ℝ] H)) (x : H) :
    W.toQCQP.objective x =
      W.quadCoeffObj * normOp (W.baseOp : H →L[ℝ] H) x ^ 2 + 2 * ⟪W.linObj, x⟫_ℝ + W.constObj := by
  rw [toQCQP_objective, normOp_sq (hA x)]

/-- Constraint functional `W.toQCQP.constraint k` in `normOp` form when `W.baseOp` has a
nonnegative quadratic form. -/
theorem toQCQP_constraint_eq_normOp (W : WeightedScalarQCQPProblem H m)
    (hA : IsNonnegQuadForm (W.baseOp : H →L[ℝ] H)) (k : Fin m) (x : H) :
    W.toQCQP.constraint k x =
      W.quadCoeffConstr k * normOp (W.baseOp : H →L[ℝ] H) x ^ 2 +
        2 * ⟪W.linConstr k, x⟫_ℝ + W.constConstr k := by
  rw [toQCQP_constraint, normOp_sq (hA x)]

/-- Combined `(m + 1)`-tuple `(b_J, b_1, ..., b_m)` of linear coefficient vectors of `W`. -/
def linearCoeffFamily (W : WeightedScalarQCQPProblem H m) : Fin (m + 1) → H :=
  Fin.cases W.linObj W.linConstr

/-- Definitional unfolding of `WeightedScalarQCQPProblem.linearCoeffFamily`. -/
theorem linearCoeffFamily_def (W : WeightedScalarQCQPProblem H m) :
    W.linearCoeffFamily = Fin.cases W.linObj W.linConstr :=
  rfl

/-- At index `0`, `W.linearCoeffFamily` is `W.linObj`. -/
@[simp, grind =]
theorem linearCoeffFamily_zero (W : WeightedScalarQCQPProblem H m) :
    W.linearCoeffFamily 0 = W.linObj :=
  rfl

/-- At index `k.succ`, `W.linearCoeffFamily` is `W.linConstr k`. -/
@[simp, grind =]
theorem linearCoeffFamily_succ (W : WeightedScalarQCQPProblem H m) (k : Fin m) :
    W.linearCoeffFamily k.succ = W.linConstr k :=
  rfl

/-- Dimension and rank hypothesis ensuring convexity of `Ω₀` for weighted-scalar QCQP: either `H`
is infinite-dimensional, or `H` is finite-dimensional and the span of `(b_J, b_1, ..., b_m)` has
strictly smaller dimension than `H`. -/
def RankCondition (W : WeightedScalarQCQPProblem H m) : Prop :=
  ¬ FiniteDimensional ℝ H ∨
    (FiniteDimensional ℝ H ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range W.linearCoeffFamily)) < Module.finrank ℝ H)

/-- Definitional unfolding of `WeightedScalarQCQPProblem.RankCondition`. -/
theorem rankCondition_def (W : WeightedScalarQCQPProblem H m) :
    W.RankCondition =
      (¬ FiniteDimensional ℝ H ∨
        (FiniteDimensional ℝ H ∧
          Module.finrank ℝ (Submodule.span ℝ (Set.range W.linearCoeffFamily)) <
            Module.finrank ℝ H)) :=
  rfl

/-- Characterization of `WeightedScalarQCQPProblem.RankCondition`. -/
@[simp, grind =]
theorem rankCondition_iff (W : WeightedScalarQCQPProblem H m) :
    W.RankCondition ↔
      ¬ FiniteDimensional ℝ H ∨
        (FiniteDimensional ℝ H ∧
          Module.finrank ℝ (Submodule.span ℝ (Set.range W.linearCoeffFamily)) <
            Module.finrank ℝ H) :=
  Iff.rfl

end WeightedScalarQCQPProblem

end Papers.arxiv_2302_07004
