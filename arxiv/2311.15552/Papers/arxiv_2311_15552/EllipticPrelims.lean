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

public import PaperLib.Analysis.FixedPoint.Defs
public import PaperLib.Analysis.Sobolev.Duality.Riesz

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Strongly Monotone Elliptic Operators on `H¹₀(Ω)` and Induced Energy Hilbert Spaces

This module formalizes, under standard Lean axioms, the elliptic functional-analytic
preliminaries from Subsection 1.2 of Andrei Stan, *"Role of partial functionals in the study of
variational systems"* (`arXiv:2311.15552v1`), together with the reusable inner-product-form Hilbert
carrier `SymmFormHilbert`:

1. **Abstract energy Hilbert carrier**: constructs `SymmFormHilbert` equipping a real vector space
   `V` with the scalar product and norm induced by a symmetric positive-definite bilinear form
   `hB : IsInnerProductForm B`, proves two-sided norm equivalence `SymmFormHilbert.equivOfBounds`
   and completeness transfer `SymmFormHilbert.completeSpace_of_equiv`, and provides the continuous
   bilinear/duality helpers `clmToBilin`, `embedViaInnerCLM`, and `dualPullbackEquiv`.
2. **Strongly monotone operators on `H¹₀(Ω)`**: defines strong monotonicity
   `IsStronglyMonotoneWith` and symmetry `IsSymmetricOp` for continuous linear operators
   `A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)`, constructs the Lax–Milgram
   continuous linear isomorphism `operatorEquiv`, embeds `L²(Ω)` into `H⁻¹(Ω)` via
   `l2ToStrongDual`, builds the operator-induced complete Hilbert space `EnergyH10` with scalar
   product `operatorInner`, norm `operatorNorm`, Sobolev equivalence `energyH10EquivW1p0`,
   continuous `L²`-value projection `energyH10ValueCLM`, and `L²`-forcing Riesz lift
   `energyH10L2Lift`, instantiates the theory on the Helmholtz Riesz operator and the Dirichlet
   Laplacian over the open unit ball `unitBall3` in `ℝ³`, proves the sharp repaired `L²`–energy
   Poincaré inequalities, and refutes the inverted `√θ` scaling on `unitBall3`.

## Main declarations

* Abstract energy Hilbert carrier: `SymmFormHilbert`, `SymmFormHilbert.equivOfBounds`,
  `SymmFormHilbert.completeSpace_of_equiv`, `clmToBilin`, `clmToBilin_def`, `clmToBilin_apply`,
  `embedViaInnerCLM`, `embedViaInnerCLM_def`, `embedViaInnerCLM_apply`, `dualPullbackEquiv`,
  `dualPullbackEquiv_apply`, `dualPullbackEquiv_symm_apply`.
* Subsection 1.2 (`H¹₀(Ω)` operators and `EnergyH10`): `IsStronglyMonotoneWith`, `IsSymmetricOp`,
  `operatorEquiv`, `bijective_of_isStronglyMonotoneWith`,
  `existsUnique_apply_eq_of_isStronglyMonotoneWith`, `l2ToStrongDual`,
  `l2ToStrongDual_apply_eq_setIntegral`, `operatorEquiv_symm_l2ToStrongDual`,
  `helmholtzRieszₗᵢ_symm_l2ToStrongDual_inner`, `operatorInner`, `operatorNorm`, `EnergyH10`,
  `energyH10_inner`, `energyH10_norm`, `energyH10EquivW1p0`, `instCompleteEnergyH10`,
  `energyH10ValueCLM`, `norm_energyH10ValueCLM_sq_le`, `norm_energyH10ValueCLM_le`,
  `norm_energyH10ValueCLM_opNorm_le`, `energyH10L2Lift`, `inner_energyH10L2Lift_left`,
  `inner_energyH10L2Lift_right`.
* Concrete operators, repaired Poincaré estimates, and unit-ball counterexample: `unitBall3`,
  `coe_unitBall3`, `isBounded_unitBall3`, `nonempty_unitBall3`, `isStronglyMonotoneWith_helmholtz`,
  `isSymmetricOp_helmholtz`, `isStronglyMonotoneWith_dirichletLaplacianCLE`,
  `isSymmetricOp_dirichletLaplacianCLE`, `unitBall3HelmholtzEnergyH10`,
  `nontrivial_unitBall3HelmholtzEnergyH10`, `norm_value_sq_le_inv_mul_operatorNorm_sq`,
  `norm_value_le_one_div_sqrt_mul_operatorNorm`,
  `norm_value_le_div_sqrt_mul_operatorNorm_of_gradient_mono`,
  `not_forall_l2Norm_le_sqrt_mul_operatorNorm_ball3`.

## Source correspondence

* `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`):
  * Subsection 1.2 (, , lines 212–231):
    `IsStronglyMonotoneWith`, `IsSymmetricOp`, `operatorEquiv`,
    `bijective_of_isStronglyMonotoneWith`, `existsUnique_apply_eq_of_isStronglyMonotoneWith`,
    `l2ToStrongDual`, `l2ToStrongDual_apply_eq_setIntegral`, `operatorEquiv_symm_l2ToStrongDual`,
    `helmholtzRieszₗᵢ_symm_l2ToStrongDual_inner`, `operatorInner`, `operatorNorm`, `EnergyH10`,
    `energyH10EquivW1p0`, `energyH10ValueCLM`, `energyH10L2Lift`.
  * Subsection 1.2 (, line 234): `norm_value_sq_le_inv_mul_operatorNorm_sq`,
    `norm_value_le_one_div_sqrt_mul_operatorNorm`,
    `norm_value_le_div_sqrt_mul_operatorNorm_of_gradient_mono`,
    `not_forall_l2Norm_le_sqrt_mul_operatorNorm_ball3`.

## Formalization Notes

* Subsection 1.2,  (line 234 of `arXiv:2311.15552v1`): from strong monotonicity
  `⟨A u, u⟩ ≥ θ |u|_{H¹₀}²`, the paper writes `|u|_{L²} ≤ √θ |u|_A`, which inverts the scaling in
  `θ`. Rearranging `θ ‖u‖_{H¹₀}² ≤ |u|_A²` instead yields `|u|_{L²} ≤ (1 / √θ) |u|_A` (or
  `(C_P / √θ) |u|_A` when `|u|_{H¹₀}` denotes the homogeneous gradient seminorm). These repaired
  bounds are proved in `norm_value_le_one_div_sqrt_mul_operatorNorm` and
  `norm_value_le_div_sqrt_mul_operatorNorm_of_gradient_mono`, while
  `not_forall_l2Norm_le_sqrt_mul_operatorNorm_ball3` exhibits an explicit symmetric strongly
  monotone operator on the open unit ball in `ℝ³` for which `|u|_{L²} ≤ √θ |u|_A` does not hold.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15552

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Abstract Energy Hilbert Carrier and Variational Helpers -/

section AbstractEnergySpace

/-- Hilbert space structure on a real vector space `V` induced by a symmetric positive-definite
bilinear form `hB : IsInnerProductForm B`. -/
@[ext]
structure SymmFormHilbert {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) where
  /-- Underlying element of `V`. -/
  val : V

namespace SymmFormHilbert

section Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {hB : IsInnerProductForm B}

instance : Zero (SymmFormHilbert hB) := ⟨⟨0⟩⟩
instance : Add (SymmFormHilbert hB) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (SymmFormHilbert hB) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (SymmFormHilbert hB) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℝ (SymmFormHilbert hB) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
instance : SMul ℕ (SymmFormHilbert hB) := ⟨fun m x ↦ ⟨m • x.val⟩⟩
instance : SMul ℤ (SymmFormHilbert hB) := ⟨fun m x ↦ ⟨m • x.val⟩⟩

/-- Underlying vector of `0 : SymmFormHilbert hB`. -/
@[simp, grind =] theorem val_zero : (0 : SymmFormHilbert hB).val = 0 := by rfl

/-- Underlying vector of `x + y` in `SymmFormHilbert hB`. -/
@[simp, grind =] theorem val_add (x y : SymmFormHilbert hB) : (x + y).val = x.val + y.val := by rfl

/-- Underlying vector of `-x` in `SymmFormHilbert hB`. -/
@[simp, grind =] theorem val_neg (x : SymmFormHilbert hB) : (-x).val = -x.val := by rfl

/-- Underlying vector of `x - y` in `SymmFormHilbert hB`. -/
@[simp, grind =] theorem val_sub (x y : SymmFormHilbert hB) : (x - y).val = x.val - y.val := by rfl

/-- Underlying vector of `c • x` in `SymmFormHilbert hB`. -/
@[simp, grind =] theorem val_smul (c : ℝ) (x : SymmFormHilbert hB) :
    (c • x).val = c • x.val := by rfl

instance : AddCommGroup (SymmFormHilbert hB) where
  add_assoc x y z := by ext1; exact add_assoc x.val y.val z.val
  zero_add x := by ext1; exact zero_add x.val
  add_zero x := by ext1; exact add_zero x.val
  nsmul m x := m • x
  nsmul_zero x := by ext1; exact zero_nsmul x.val
  nsmul_succ m x := by ext1; exact succ_nsmul x.val m
  zsmul m x := m • x
  zsmul_zero' x := by ext1; exact zero_zsmul x.val
  zsmul_succ' m x := by ext1; exact SubNegMonoid.zsmul_succ' m x.val
  zsmul_neg' m x := by ext1; exact SubNegMonoid.zsmul_neg' m x.val
  neg_add_cancel x := by ext1; exact neg_add_cancel x.val
  add_comm x y := by ext1; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext1; exact sub_eq_add_neg x.val y.val

instance : Module ℝ (SymmFormHilbert hB) where
  one_smul x := by ext1; exact one_smul ℝ x.val
  mul_smul c d x := by ext1; exact mul_smul c d x.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c x y := by ext1; exact smul_add c x.val y.val
  add_smul c d x := by ext1; exact add_smul c d x.val
  zero_smul x := by ext1; exact zero_smul ℝ x.val

variable (hB) in
/-- `InnerProductSpace.Core` on `SymmFormHilbert hB`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (SymmFormHilbert hB) where
  inner x y := B x.val y.val
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial]; exact hB.symm y.val x.val
  re_inner_nonneg x := by rw [RCLike.re_to_real]; exact hB.apply_self_nonneg x.val
  add_left x y z := by change B (x.val + y.val) z.val = _; rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change B (r • x.val) y.val = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
  definite x hx := by ext1; exact hB.apply_self_eq_zero_iff.mp hx

instance : NormedAddCommGroup (SymmFormHilbert hB) := (innerCore hB).toNormedAddCommGroup
instance : InnerProductSpace ℝ (SymmFormHilbert hB) :=
  InnerProductSpace.ofCore (innerCore hB).toCore

/-- Inner product on `SymmFormHilbert hB` evaluates `B` on the underlying elements. -/
@[simp, grind =] theorem inner_eq (x y : SymmFormHilbert hB) :
    ⟪x, y⟫_ℝ = B x.val y.val := by rfl

/-- Squared norm on `SymmFormHilbert hB` equals `B x.val x.val`. -/
theorem norm_sq_eq (x : SymmFormHilbert hB) : ‖x‖ ^ 2 = B x.val x.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- Norm on `SymmFormHilbert hB` equals `√(B x.val x.val)`. -/
theorem norm_eq_sqrt (x : SymmFormHilbert hB) : ‖x‖ = Real.sqrt (B x.val x.val) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq]

end Core

/-- Continuous linear isomorphism `SymmFormHilbert hB ≃L[ℝ] V` from two-sided quadratic bounds. -/
def equivOfBounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {c M : ℝ} (hc : 0 < c)
    (hlow : ∀ u : V, c * ‖u‖ ≤ Real.sqrt (B u u))
    (hupp : ∀ u : V, Real.sqrt (B u u) ≤ M * ‖u‖) :
    SymmFormHilbert hB ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := SymmFormHilbert.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      c⁻¹ fun x ↦ by
        change ‖x.val‖ ≤ c⁻¹ * ‖x‖
        rw [le_inv_mul_iff₀ hc, norm_eq_sqrt]
        exact hlow x.val)
    (LinearMap.mkContinuous
      { toFun := SymmFormHilbert.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      M fun u ↦ by
        change ‖(⟨u⟩ : SymmFormHilbert hB)‖ ≤ M * ‖u‖
        rw [norm_eq_sqrt]
        exact hupp u)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Forward evaluation of `SymmFormHilbert.equivOfBounds` extracts `x.val`. -/
@[simp, grind =] theorem equivOfBounds_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {c M : ℝ} (hc : 0 < c)
    (hlow : ∀ u : V, c * ‖u‖ ≤ Real.sqrt (B u u))
    (hupp : ∀ u : V, Real.sqrt (B u u) ≤ M * ‖u‖)
    (x : SymmFormHilbert hB) :
    equivOfBounds hB hc hlow hupp x = x.val := by rfl

/-- Inverse evaluation of `SymmFormHilbert.equivOfBounds` wraps `u` as `⟨u⟩`. -/
@[simp, grind =] theorem equivOfBounds_symm_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {c M : ℝ} (hc : 0 < c)
    (hlow : ∀ u : V, c * ‖u‖ ≤ Real.sqrt (B u u))
    (hupp : ∀ u : V, Real.sqrt (B u u) ≤ M * ‖u‖) (u : V) :
    (equivOfBounds hB hc hlow hupp).symm u = ⟨u⟩ := by rfl

end SymmFormHilbert

private lemma completeSpace_of_continuousLinearEquiv {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : X ≃L[ℝ] Y) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w, hw⟩ :=
    cauchySeq_tendsto_of_complete (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm w, ?_⟩
  exact (e.symm.continuous.continuousAt.tendsto.comp hw).congr
    fun k ↦ e.symm_apply_apply (u k)

/-- Completeness of `SymmFormHilbert hB` transferred from any continuous linear equivalence with a
complete normed space `V`. -/
theorem SymmFormHilbert.completeSpace_of_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {hB : IsInnerProductForm B}
    (e : SymmFormHilbert hB ≃L[ℝ] V) :
    CompleteSpace (SymmFormHilbert hB) :=
  completeSpace_of_continuousLinearEquiv e

private lemma clm_map_add_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] StrongDual ℝ V) (u v w : V) :
    B (u + v) w = B u w + B v w := by
  rw [map_add, add_apply]

private lemma clm_map_smul_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] StrongDual ℝ V) (r : ℝ) (u v : V) :
    B (r • u) v = r * B u v := by
  rw [map_smul, smul_apply, smul_eq_mul]

/-- Convert `B : V →L[ℝ] StrongDual ℝ V` into an algebraic bilinear map `V →ₗ[ℝ] V →ₗ[ℝ] ℝ`. -/
def clmToBilin {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] StrongDual ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦ (B u).toLinearMap
    map_add' := fun u v ↦ by ext w; simp
    map_smul' := fun r u ↦ by ext w; simp }

/-- Explicit formula unfolding `clmToBilin`. -/
theorem clmToBilin_def {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] StrongDual ℝ V) (u : V) :
    clmToBilin B u = (B u).toLinearMap := by rfl

/-- Pointwise evaluation of `clmToBilin B u v`. -/
@[simp, grind =] theorem clmToBilin_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] StrongDual ℝ V) (u v : V) :
    clmToBilin B u v = B u v := by rfl

/-- Continuous linear map `H →L[ℝ] StrongDual ℝ V` sending `h : H` to `v ↦ ⟪h, val v⟫_ℝ` along a
continuous linear map `val : V →L[ℝ] H`. -/
def embedViaInnerCLM {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (val : V →L[ℝ] H) :
    H →L[ℝ] StrongDual ℝ V :=
  (innerSL ℝ (E := H)).bilinearComp (ContinuousLinearMap.id ℝ H) val

/-- Definitional unfolding of `embedViaInnerCLM`. -/
theorem embedViaInnerCLM_def {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (val : V →L[ℝ] H) :
    embedViaInnerCLM val =
      (innerSL ℝ (E := H)).bilinearComp (ContinuousLinearMap.id ℝ H) val := by rfl

/-- Pointwise evaluation of `embedViaInnerCLM val h v` as `⟪h, val v⟫_ℝ`. -/
@[simp, grind =] theorem embedViaInnerCLM_apply {V H : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (val : V →L[ℝ] H) (h : H) (v : V) :
    embedViaInnerCLM val h v = ⟪h, val v⟫_ℝ := by
  rw [embedViaInnerCLM_def, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply]

/-- Continuous linear equivalence `StrongDual ℝ Y ≃L[ℝ] StrongDual ℝ X` pulling back continuous
linear functionals along `e : X ≃L[ℝ] Y`. -/
def dualPullbackEquiv {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) :
    StrongDual ℝ Y ≃L[ℝ] StrongDual ℝ X :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun f ↦ f.comp e.toContinuousLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ‖e.toContinuousLinearMap‖ fun f ↦
        (f.opNorm_comp_le e.toContinuousLinearMap).trans_eq (mul_comm _ _))
    (LinearMap.mkContinuous
      { toFun := fun g ↦ g.comp e.symm.toContinuousLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ‖e.symm.toContinuousLinearMap‖ fun g ↦
        (g.opNorm_comp_le e.symm.toContinuousLinearMap).trans_eq (mul_comm _ _))
    (fun f ↦ by ext y; exact congrArg f (e.apply_symm_apply y))
    (fun g ↦ by ext x; exact congrArg g (e.symm_apply_apply x))

/-- Forward evaluation of `dualPullbackEquiv e` precomposes with `e`. -/
@[simp, grind =] theorem dualPullbackEquiv_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (f : StrongDual ℝ Y) :
    dualPullbackEquiv e f = f.comp e.toContinuousLinearMap := by rfl

/-- Inverse evaluation of `dualPullbackEquiv e` precomposes with `e.symm`. -/
@[simp, grind =] theorem dualPullbackEquiv_symm_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (g : StrongDual ℝ X) :
    (dualPullbackEquiv e).symm g = g.comp e.symm.toContinuousLinearMap := by rfl

private lemma isCoercive_of_norm_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ u : V, C * ‖u‖ ^ 2 ≤ B u u) :
    IsCoercive B := by
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact h u

private def laxMilgramRieszEquiv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    V ≃L[ℝ] StrongDual ℝ V :=
  hB.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv

private lemma laxMilgramRieszEquiv_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (u : V) : laxMilgramRieszEquiv hB u = B u := by
  ext v
  change InnerProductSpace.toDual ℝ V (hB.continuousLinearEquivOfBilin u) v = B u v
  rw [InnerProductSpace.toDual_apply_apply, IsCoercive.continuousLinearEquivOfBilin_apply]

private lemma apply_laxMilgramRieszEquiv_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (h : StrongDual ℝ V) : B ((laxMilgramRieszEquiv hB).symm h) = h := by
  rw [← laxMilgramRieszEquiv_apply hB]
  exact (laxMilgramRieszEquiv hB).apply_symm_apply h

private lemma laxMilgramRieszEquiv_symm_apply_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (u : V) : (laxMilgramRieszEquiv hB).symm (B u) = u := by
  rw [← laxMilgramRieszEquiv_apply hB]
  exact (laxMilgramRieszEquiv hB).symm_apply_apply u

private lemma bijective_of_isCoercive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    Function.Bijective B := by
  have heq : (B : V → StrongDual ℝ V) = fun u ↦ laxMilgramRieszEquiv hB u :=
    funext fun u ↦ (laxMilgramRieszEquiv_apply hB u).symm
  rw [heq]
  exact (laxMilgramRieszEquiv hB).bijective

private lemma bilinear_diag_nonneg {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {θ : ℝ} (hθ : 0 < θ) (h : ∀ u : V, θ * ‖u‖ ^ 2 ≤ B u u) (u : V) :
    0 ≤ B u u :=
  (mul_nonneg hθ.le (sq_nonneg ‖u‖)).trans (h u)

private lemma bilinear_diag_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {θ : ℝ} (hθ : 0 < θ) (h : ∀ u : V, θ * ‖u‖ ^ 2 ≤ B u u)
    {u : V} (hu : u ≠ 0) : 0 < B u u :=
  (mul_pos hθ (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le (h u)

private lemma bilinear_diag_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {θ : ℝ} (hθ : 0 < θ) (h : ∀ u : V, θ * ‖u‖ ^ 2 ≤ B u u) (u : V) :
    B u u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by subst hu; exact map_zero (B 0)⟩
  by_contra hne
  exact (bilinear_diag_pos hθ h hne).ne' h0

private lemma sqrt_bilinear_le_sqrt_opNorm_mul_norm {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    Real.sqrt (B u u) ≤ Real.sqrt ‖B‖ * ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (norm_nonneg B)]
  refine Real.sqrt_le_sqrt ?_
  calc B u u ≤ |B u u| := le_abs_self _
    _ = ‖B u u‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
    _ ≤ (‖B‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg u)
    _ = ‖B‖ * ‖u‖ ^ 2 := by ring

private lemma riesz_symm_apply_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] StrongDual ℝ V)
    (he : e = InnerProductSpace.toDual ℝ V) (f : StrongDual ℝ V) (v : V) :
    ⟪e.symm f, v⟫_ℝ = f v := by
  subst he
  exact InnerProductSpace.toDual_symm_apply

private lemma riesz_apply_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] StrongDual ℝ V) (he : e = InnerProductSpace.toDual ℝ V)
    (u v : V) : (e.toContinuousLinearEquiv : V →L[ℝ] StrongDual ℝ V) u v = ⟪u, v⟫_ℝ := by
  subst he
  exact InnerProductSpace.toDual_apply_apply

private lemma riesz_isStronglyMonotone_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] StrongDual ℝ V)
    (he : e = InnerProductSpace.toDual ℝ V) :
    0 < (1 : ℝ) ∧
      ∀ u : V, (1 : ℝ) * ‖u‖ ^ 2 ≤ (e.toContinuousLinearEquiv : V →L[ℝ] StrongDual ℝ V) u u := by
  refine ⟨zero_lt_one, fun u ↦ ?_⟩
  rw [riesz_apply_inner e he, one_mul, real_inner_self_eq_norm_sq]

private lemma riesz_isSymmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] StrongDual ℝ V) (he : e = InnerProductSpace.toDual ℝ V) :
    ∀ u v : V, (e.toContinuousLinearEquiv : V →L[ℝ] StrongDual ℝ V) u v =
      (e.toContinuousLinearEquiv : V →L[ℝ] StrongDual ℝ V) v u := fun u v ↦ by
  rw [riesz_apply_inner e he, riesz_apply_inner e he, real_inner_comm]

private lemma sqrt_riesz_self_eq_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] StrongDual ℝ V) (he : e = InnerProductSpace.toDual ℝ V)
    (u : V) :
    Real.sqrt ((e.toContinuousLinearEquiv : V →L[ℝ] StrongDual ℝ V) u u) = ‖u‖ := by
  rw [riesz_apply_inner e he, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]

private lemma abstract_scaled_riesz_counterexample {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedAddCommGroup G]
    (e : V ≃ₗᵢ[ℝ] StrongDual ℝ V) (he : e = InnerProductSpace.toDual ℝ V)
    (val : V → H) (grad : V → G)
    (hval_le : ∀ w : V, ‖val w‖ ≤ ‖w‖) (hgrad_le : ∀ w : V, ‖grad w‖ ^ 2 ≤ ‖w‖ ^ 2)
    {u : V} (hu : val u ≠ 0) :
    ∃ (θ : ℝ) (A : V →L[ℝ] StrongDual ℝ V),
      (0 < θ ∧ ∀ w : V, θ * ‖w‖ ^ 2 ≤ A w w) ∧ (∀ w₁ w₂ : V, A w₁ w₂ = A w₂ w₁) ∧
      (∀ w : V, θ * ‖grad w‖ ^ 2 ≤ A w w) ∧
      ¬ (‖val u‖ ≤ Real.sqrt θ * Real.sqrt (A u u)) := by
  have hval_pos : 0 < ‖val u‖ := norm_pos_iff.mpr hu
  have hu_pos : 0 < ‖u‖ := hval_pos.trans_le (hval_le u)
  let r : ℝ := ‖val u‖ / (2 * ‖u‖)
  have hr_pos : 0 < r := div_pos hval_pos (by positivity)
  have hr_le_half : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith [hval_le u]
  let θ : ℝ := r ^ 2
  have hθ_pos : 0 < θ := sq_pos_of_pos hr_pos
  let A : V →L[ℝ] StrongDual ℝ V := θ • (e.toContinuousLinearEquiv : V →L[ℝ] StrongDual ℝ V)
  have hA (w₁ w₂ : V) : A w₁ w₂ = θ * ⟪w₁, w₂⟫_ℝ := by
    dsimp [A]
    rw [smul_apply, smul_apply, smul_eq_mul, riesz_apply_inner e he]
  refine ⟨θ, A, ⟨hθ_pos, fun w ↦ ?_⟩, fun w₁ w₂ ↦ ?_, fun w ↦ ?_, ?_⟩
  · rw [hA, real_inner_self_eq_norm_sq]
  · rw [hA, hA, real_inner_comm]
  · rw [hA, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left (hgrad_le w) hθ_pos.le
  · have hsqrt_θ : Real.sqrt θ = r := Real.sqrt_sq hr_pos.le
    have hsqrt_A : Real.sqrt (A u u) = ‖val u‖ / 2 := by
      rw [hA, real_inner_self_eq_norm_sq, Real.sqrt_mul hθ_pos.le, hsqrt_θ, Real.sqrt_sq hu_pos.le]
      dsimp [r]
      field_simp [hu_pos.ne']
    rw [hsqrt_θ, hsqrt_A, not_le]
    have hmul : r * (‖val u‖ / 2) ≤ (1 / 2) * (‖val u‖ / 2) :=
      mul_le_mul_of_nonneg_right hr_le_half (by positivity)
    linarith

end AbstractEnergySpace

/-! ### Subsection 1.2: Strongly Monotone Operators on `H¹₀(Ω)` and Induced Energy Hilbert Space -/

section EllipticOperator

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Strong monotonicity of a continuous linear operator
`A : W^{1,2}_0(Ω) →L[ℝ] H⁻¹(Ω)` with positive coercivity constant `θ > 0`:
`θ ‖u‖² ≤ ⟨A u, u⟩` for every `u ∈ H¹₀(Ω)`. -/
def IsStronglyMonotoneWith (θ : ℝ)
    (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) : Prop :=
  0 < θ ∧ ∀ u : W1p0 volume Ω 2, θ * ‖u‖ ^ 2 ≤ A u u

/-- Definitional unfolding of `IsStronglyMonotoneWith`. -/
theorem isStronglyMonotoneWith_def (θ : ℝ)
    (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) :
    IsStronglyMonotoneWith θ A = (0 < θ ∧ ∀ u : W1p0 volume Ω 2, θ * ‖u‖ ^ 2 ≤ A u u) := by rfl

/-- Equivalence characterization of `IsStronglyMonotoneWith`. -/
@[simp, grind =]
theorem isStronglyMonotoneWith_iff {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)} :
    IsStronglyMonotoneWith θ A ↔ 0 < θ ∧ ∀ u : W1p0 volume Ω 2, θ * ‖u‖ ^ 2 ≤ A u u := by rfl

/-- Symmetry of a continuous linear operator `A : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)` with respect to the
canonical duality pairing: `⟨A u, v⟩ = ⟨A v, u⟩` for all `u, v ∈ H¹₀(Ω)`. -/
def IsSymmetricOp
    (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) : Prop :=
  ∀ u v : W1p0 volume Ω 2, A u v = A v u

/-- Definitional unfolding of `IsSymmetricOp`. -/
theorem isSymmetricOp_def
    (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) :
    IsSymmetricOp A = ∀ u v : W1p0 volume Ω 2, A u v = A v u := by rfl

/-- Equivalence characterization of `IsSymmetricOp`. -/
@[simp, grind =]
theorem isSymmetricOp_iff
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)} :
    IsSymmetricOp A ↔ ∀ u v : W1p0 volume Ω 2, A u v = A v u := by rfl

namespace IsStronglyMonotoneWith

variable {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}

/-- Positivity of the coercivity constant `θ`. -/
theorem pos (hA : IsStronglyMonotoneWith θ A) : 0 < θ := hA.1

/-- Lower bound `θ ‖u‖² ≤ ⟨A u, u⟩`. -/
theorem coercive_le (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    θ * ‖u‖ ^ 2 ≤ A u u := hA.2 u

/-- Diagonal nonnegativity `0 ≤ ⟨A u, u⟩` for a strongly monotone operator. -/
theorem apply_self_nonneg (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    0 ≤ A u u := bilinear_diag_nonneg (V := W1p0 volume Ω 2) hA.1 hA.2 u

/-- Strict diagonal positivity `0 < ⟨A u, u⟩` for `u ≠ 0`. -/
theorem apply_self_pos (hA : IsStronglyMonotoneWith θ A) {u : W1p0 volume Ω 2} (hu : u ≠ 0) :
    0 < A u u := bilinear_diag_pos (V := W1p0 volume Ω 2) hA.1 hA.2 hu

/-- Definite vanishing `⟨A u, u⟩ = 0 ↔ u = 0` for a strongly monotone operator. -/
theorem apply_self_eq_zero_iff (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    A u u = 0 ↔ u = 0 := bilinear_diag_eq_zero_iff (V := W1p0 volume Ω 2) hA.1 hA.2 u

/-- Any strongly monotone operator `A : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)` is coercive as a continuous bilinear
form on `H¹₀(Ω)`. -/
theorem isCoercive (hA : IsStronglyMonotoneWith θ A) : IsCoercive A :=
  isCoercive_of_norm_sq_le (V := W1p0 volume Ω 2) hA.1 hA.2

/-- A symmetric strongly monotone operator induces an `IsInnerProductForm` on `H¹₀(Ω)`. -/
theorem isInnerProductForm (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    IsInnerProductForm (clmToBilin A) :=
  isInnerProductForm_iff.mpr ⟨hsym, fun _ hx ↦ hA.apply_self_pos hx⟩

end IsStronglyMonotoneWith

/-- **Lax–Milgram continuous linear isomorphism** `H¹₀(Ω) ≃L[ℝ] H⁻¹(Ω)` induced by a strongly
monotone continuous linear operator `A`. -/
def operatorEquiv {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) :
    W1p0 volume Ω 2 ≃L[ℝ] StrongDual ℝ (W1p0 volume Ω 2) :=
  laxMilgramRieszEquiv (V := W1p0 volume Ω 2) hA.isCoercive

/-- Explicit Lax–Milgram composition formula for `operatorEquiv`. -/
theorem operatorEquiv_def {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) :
    operatorEquiv hA =
      hA.isCoercive.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ (W1p0 volume Ω 2)).toContinuousLinearEquiv := by rfl

/-- Forward evaluation of `operatorEquiv hA` coincides with `A`. -/
@[simp, grind =]
theorem operatorEquiv_apply {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    operatorEquiv hA u = A u :=
  laxMilgramRieszEquiv_apply (V := W1p0 volume Ω 2) hA.isCoercive u

/-- Right-inverse identity `A ((operatorEquiv hA).symm h) = h` for all `h ∈ H⁻¹(Ω)`. -/
@[simp, grind =]
theorem apply_operatorEquiv_symm {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (h : StrongDual ℝ (W1p0 volume Ω 2)) :
    A ((operatorEquiv hA).symm h) = h :=
  apply_laxMilgramRieszEquiv_symm (V := W1p0 volume Ω 2) hA.isCoercive h

/-- Left-inverse identity `(operatorEquiv hA).symm (A u) = u` for all `u ∈ H¹₀(Ω)`. -/
@[simp, grind =]
theorem operatorEquiv_symm_apply_eq {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    (operatorEquiv hA).symm (A u) = u :=
  laxMilgramRieszEquiv_symm_apply_eq (V := W1p0 volume Ω 2) hA.isCoercive u

/-- Every strongly monotone continuous linear operator `A : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)` is bijective. -/
theorem bijective_of_isStronglyMonotoneWith {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) : Function.Bijective A :=
  bijective_of_isCoercive (V := W1p0 volume Ω 2) hA.isCoercive

/-- Unique solvability of `A u = h` in `H¹₀(Ω)` for every `h ∈ H⁻¹(Ω)` when `A` is strongly
monotone. -/
theorem existsUnique_apply_eq_of_isStronglyMonotoneWith {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (h : StrongDual ℝ (W1p0 volume Ω 2)) :
    ∃! u : W1p0 volume Ω 2, A u = h :=
  (bijective_of_isStronglyMonotoneWith hA).existsUnique h

/-- Canonical continuous linear embedding `L²(Ω) →L[ℝ] H⁻¹(Ω)` sending `h ∈ L²(Ω)` to the
functional `v ↦ ⟪h, v⟫_{L²(Ω)}`. -/
def l2ToStrongDual (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      StrongDual ℝ (W1p0 volume Ω 2) :=
  embedViaInnerCLM (V := W1p0 volume Ω 2) (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional unfolding of `l2ToStrongDual`. -/
theorem l2ToStrongDual_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    l2ToStrongDual Ω =
      (innerSL ℝ
        (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))).bilinearComp
        (ContinuousLinearMap.id ℝ _)
        (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Evaluation of `l2ToStrongDual Ω h` against `v ∈ H¹₀(Ω)` as an `L²(Ω)` inner product. -/
@[simp, grind =]
theorem l2ToStrongDual_apply
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v : W1p0 volume Ω 2) :
    l2ToStrongDual Ω h v = ⟪h, W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
  (embedViaInnerCLM_apply (V := W1p0 volume Ω 2)
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) h v).trans
    (congrArg (inner ℝ h) (W1p0.valueL_apply (mu := volume) (Omega := Ω) (p := 2) v))

/-- Integral representation `l2ToStrongDual Ω h v = ∫ x in Ω, h x * v x` for `h ∈ L²(Ω)` and
`v ∈ H¹₀(Ω)`. -/
theorem l2ToStrongDual_apply_eq_setIntegral
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v : W1p0 volume Ω 2) :
    l2ToStrongDual Ω h v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), h x * W1p.value (v : W1p volume Ω 2) x := by
  rw [l2ToStrongDual_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Variational identity `⟨A (A⁻¹ h), v⟩ = ⟪h, v⟫_{L²(Ω)}` for forcing data `h ∈ L²(Ω)` embedded
into `H⁻¹(Ω)`. -/
theorem operatorEquiv_symm_l2ToStrongDual {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v : W1p0 volume Ω 2) :
    A ((operatorEquiv hA).symm (l2ToStrongDual Ω h)) v =
      ⟪h, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rw [apply_operatorEquiv_symm, l2ToStrongDual_apply]

/-- Under the canonical Riesz identification `helmholtzRieszₗᵢ : H¹₀(Ω) ≃ₗᵢ[ℝ] H⁻¹(Ω)`, the
representative `u_h` of `h ∈ L²(Ω)` satisfies `⟪u_h, v⟫_{H¹₀(Ω)} = ⟪h, v⟫_{L²(Ω)}`. -/
theorem helmholtzRieszₗᵢ_symm_l2ToStrongDual_inner
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (v : W1p0 volume Ω 2) :
    ⟪(W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω)).symm (l2ToStrongDual Ω h), v⟫_ℝ =
      ⟪h, W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
  (riesz_symm_apply_inner (V := W1p0 volume Ω 2)
    (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω))
    (W1p0.helmholtzRieszₗᵢ_def (mu := volume) (Omega := Ω)) (l2ToStrongDual Ω h) v).trans
    (l2ToStrongDual_apply h v)

/-- Operator-induced bilinear pairing `(u, v)_A := ⟨A u, v⟩` on `H¹₀(Ω)`. -/
def operatorInner (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (u v : W1p0 volume Ω 2) : ℝ := A u v

/-- Definitional unfolding of `operatorInner`. -/
theorem operatorInner_def (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) :
    operatorInner A = fun u v ↦ A u v := by rfl

/-- Evaluation of `operatorInner A u v`. -/
@[simp, grind =]
theorem operatorInner_apply (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (u v : W1p0 volume Ω 2) : operatorInner A u v = A u v := by rfl

/-- Operator-induced energy functional `|u|_A := √⟨A u, u⟩` on `H¹₀(Ω)`. -/
def operatorNorm (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (u : W1p0 volume Ω 2) : ℝ := formNorm (clmToBilin (V := W1p0 volume Ω 2) A) u

/-- Definitional unfolding of `operatorNorm`. -/
theorem operatorNorm_def (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (u : W1p0 volume Ω 2) : operatorNorm A u = Real.sqrt (A u u) :=
  formNorm_def (clmToBilin (V := W1p0 volume Ω 2) A) u

/-- Nonnegativity of `operatorNorm A u`. -/
theorem operatorNorm_nonneg (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (u : W1p0 volume Ω 2) : 0 ≤ operatorNorm A u :=
  formNorm_nonneg (clmToBilin (V := W1p0 volume Ω 2) A) u

/-- Evaluation of `operatorNorm A` at `0`. -/
@[simp, grind =]
theorem operatorNorm_zero (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) :
    operatorNorm A 0 = 0 := formNorm_zero (clmToBilin (V := W1p0 volume Ω 2) A)

/-- Positive homogeneity `operatorNorm A (c • u) = |c| * operatorNorm A u`. -/
theorem operatorNorm_smul (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (c : ℝ) (u : W1p0 volume Ω 2) :
    operatorNorm A (c • u) = |c| * operatorNorm A u :=
  formNorm_smul (clmToBilin (V := W1p0 volume Ω 2) A) c u

/-- Negation invariance of `operatorNorm A`. -/
@[simp, grind =]
theorem operatorNorm_neg (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2))
    (u : W1p0 volume Ω 2) : operatorNorm A (-u) = operatorNorm A u :=
  formNorm_neg (clmToBilin (V := W1p0 volume Ω 2) A) u

/-- Squaring `operatorNorm A u` recovers `⟨A u, u⟩` whenever `0 ≤ ⟨A u, u⟩`. -/
@[simp]
theorem operatorNorm_sq_of_nonneg {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    {u : W1p0 volume Ω 2} (hu : 0 ≤ A u u) :
    operatorNorm A u ^ 2 = A u u := Real.sq_sqrt hu

/-- For a strongly monotone operator `A`, `(operatorNorm A u)² = ⟨A u, u⟩`. -/
theorem operatorNorm_sq {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    operatorNorm A u ^ 2 = A u u := operatorNorm_sq_of_nonneg (hA.apply_self_nonneg u)

/-- Lower norm comparison `√θ ‖u‖ ≤ |u|_A` for a `θ`-strongly monotone operator `A`. -/
theorem sqrt_mul_norm_le_operatorNorm {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    Real.sqrt θ * ‖u‖ ≤ operatorNorm A u := by
  refine le_of_sq_le_sq ?_ (operatorNorm_nonneg A u)
  rw [mul_pow, Real.sq_sqrt hA.1.le, operatorNorm_sq hA u]
  exact hA.2 u

/-- Upper norm comparison `|u|_A ≤ √‖A‖ ‖u‖` for any continuous linear operator
`A : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)`. -/
theorem operatorNorm_le_sqrt_opNorm_mul_norm
    (A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) (u : W1p0 volume Ω 2) :
    operatorNorm A u ≤ Real.sqrt ‖A‖ * ‖u‖ :=
  sqrt_bilinear_le_sqrt_opNorm_mul_norm (V := W1p0 volume Ω 2) A u

/-! #### Repaired `L²`–energy Poincaré inequalities -/

/-- **Repaired squared `L²`–energy inequality**: if `A` is `θ`-strongly monotone on `H¹₀(Ω)`, then
`‖u‖_{L²(Ω)}² ≤ θ⁻¹ |u|_A²` for every `u ∈ H¹₀(Ω)`. -/
theorem norm_value_sq_le_inv_mul_operatorNorm_sq {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤ θ⁻¹ * operatorNorm A u ^ 2 := by
  have hval_le : ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (Submodule.norm_coe u ▸ W1p.norm_value_le (u : W1p volume Ω 2)) 2
  rw [operatorNorm_sq hA u, le_inv_mul_iff₀ hA.1]
  exact (mul_le_mul_of_nonneg_left hval_le hA.1.le).trans (hA.2 u)

/-- **Repaired `L²`–energy Poincaré inequality**: if `A` is `θ`-strongly monotone on `H¹₀(Ω)`, then
`‖u‖_{L²(Ω)} ≤ (1 / √θ) |u|_A` for every `u ∈ H¹₀(Ω)`. -/
theorem norm_value_le_one_div_sqrt_mul_operatorNorm {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ ≤ (1 / Real.sqrt θ) * operatorNorm A u := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by have := hA.1; positivity) (operatorNorm_nonneg A u))
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hA.1.le, one_div]
  exact norm_value_sq_le_inv_mul_operatorNorm_sq hA u

private lemma subset_ball_of_isBounded {E : Type*} [PseudoMetricSpace E] [Zero E] {S : Set E}
    (hb : Bornology.IsBounded S) : ∃ R : ℝ, 0 < R ∧ S ⊆ Metric.ball 0 R := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : E)
  exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1),
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))⟩

private lemma poincare_div_sqrt_bound {C_P θ vn gn an : ℝ}
    (hCP : 0 < C_P) (hθ : 0 < θ) (hvn_gn : vn ≤ C_P * gn) (hgn_an : θ * gn ^ 2 ≤ an) :
    vn ≤ (C_P / Real.sqrt θ) * Real.sqrt an := by
  have han : 0 ≤ an := (mul_nonneg hθ.le (sq_nonneg gn)).trans hgn_an
  have hgle : Real.sqrt θ * gn ≤ Real.sqrt an := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg an)
    rwa [mul_pow, Real.sq_sqrt hθ.le, Real.sq_sqrt han]
  have hsq_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hid : C_P * gn = (C_P / Real.sqrt θ) * (Real.sqrt θ * gn) := by
    field_simp [hsq_pos.ne']
  exact hvn_gn.trans (hid.trans_le (mul_le_mul_of_nonneg_left hgle (div_nonneg hCP.le hsq_pos.le)))

private lemma exists_poincare_w1p0_of_isBounded {m : ℕ} (hm : 0 < m)
    {U : Opens (EuclideanSpace ℝ (Fin m))}
    (hb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ C_P > 0, ∀ u : W1p0 volume U 2,
      ‖W1p.value (u : W1p volume U 2)‖ ≤ C_P * ‖W1p.gradient (u : W1p volume U 2)‖ :=
  @Nat.casesOn
    (fun k ↦ 0 < k → ∀ (V : Opens (EuclideanSpace ℝ (Fin k))),
      Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin k))) →
      ∃ C_P > 0, ∀ u : W1p0 volume V 2,
        ‖W1p.value (u : W1p volume V 2)‖ ≤ C_P * ‖W1p.gradient (u : W1p volume V 2)‖)
    m
    (fun h0 _ _ ↦ absurd h0 (lt_irrefl 0))
    (fun _ _ V hb' ↦
      let hsub := subset_ball_of_isBounded hb'
      ⟨2 * hsub.choose, mul_pos zero_lt_two hsub.choose_spec.1, fun u ↦
        W1p.norm_value_le_mul_norm_gradient_of_subset_ball (Omega := V) (p := 2) hsub.choose_spec.2
          ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)⟩)
    hm U hb

/-- **Gradient-coercive `L²`–energy Poincaré inequality on bounded domains**: on any bounded open
set `Ω ⊆ ℝ^n` (`0 < n`), there exists a domain constant `C_P > 0` such that for every `θ > 0` and
every continuous linear operator `A : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)` satisfying
`θ ‖∇u‖_{L²(Ω)}² ≤ ⟨A u, u⟩`, one has `‖u‖_{L²(Ω)} ≤ (C_P / √θ) |u|_A` for all `u ∈ H¹₀(Ω)`. -/
theorem norm_value_le_div_sqrt_mul_operatorNorm_of_gradient_mono (hn : 0 < n)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C_P > 0, ∀ {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)},
      0 < θ → (∀ u : W1p0 volume Ω 2, θ * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 ≤ A u u) →
      ∀ u : W1p0 volume Ω 2,
        ‖W1p.value (u : W1p volume Ω 2)‖ ≤ (C_P / Real.sqrt θ) * operatorNorm A u :=
  let hp := exists_poincare_w1p0_of_isBounded hn hb
  ⟨hp.choose, hp.choose_spec.1, fun hθ hgrad u ↦
    poincare_div_sqrt_bound hp.choose_spec.1 hθ (hp.choose_spec.2 u) (hgrad u)⟩

/-! #### Induced complete Hilbert space `EnergyH10`, `L²` projection, and Riesz lift -/

/-- **Energy Hilbert space `EnergyH10 hA hsym`**: `W^{1,2}_0(Ω)` equipped with the scalar product
`⟪x, y⟫_ℝ = ⟨A x, y⟩` and norm `‖x‖ = |x|_A = √⟨A x, x⟩` induced by a symmetric strongly monotone
operator `A : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)`. -/
@[ext]
structure EnergyH10 {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) where
  /-- Underlying `H¹₀(Ω)` Sobolev function. -/
  val : W1p0 volume Ω 2

namespace EnergyH10

section Core

variable {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
  {hA : IsStronglyMonotoneWith θ A} {hsym : IsSymmetricOp A}

instance : Zero (EnergyH10 hA hsym) := ⟨⟨0⟩⟩
instance : Add (EnergyH10 hA hsym) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (EnergyH10 hA hsym) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (EnergyH10 hA hsym) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℝ (EnergyH10 hA hsym) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
instance : SMul ℕ (EnergyH10 hA hsym) := ⟨fun m x ↦ ⟨m • x.val⟩⟩
instance : SMul ℤ (EnergyH10 hA hsym) := ⟨fun m x ↦ ⟨m • x.val⟩⟩

/-- Underlying Sobolev function of `0 : EnergyH10 hA hsym`. -/
@[simp, grind =] theorem val_zero : (0 : EnergyH10 hA hsym).val = 0 := by rfl

/-- Underlying Sobolev function of `x + y` in `EnergyH10 hA hsym`. -/
@[simp, grind =] theorem val_add (x y : EnergyH10 hA hsym) :
    (x + y).val = x.val + y.val := by rfl

/-- Underlying Sobolev function of `-x` in `EnergyH10 hA hsym`. -/
@[simp, grind =] theorem val_neg (x : EnergyH10 hA hsym) : (-x).val = -x.val := by rfl

/-- Underlying Sobolev function of `x - y` in `EnergyH10 hA hsym`. -/
@[simp, grind =] theorem val_sub (x y : EnergyH10 hA hsym) :
    (x - y).val = x.val - y.val := by rfl

/-- Underlying Sobolev function of `c • x` in `EnergyH10 hA hsym`. -/
@[simp, grind =] theorem val_smul (c : ℝ) (x : EnergyH10 hA hsym) :
    (c • x).val = c • x.val := by rfl

instance : AddCommGroup (EnergyH10 hA hsym) where
  add_assoc x y z := by ext1; exact add_assoc x.val y.val z.val
  zero_add x := by ext1; exact zero_add x.val
  add_zero x := by ext1; exact add_zero x.val
  nsmul m x := m • x
  nsmul_zero x := by ext1; exact zero_nsmul x.val
  nsmul_succ m x := by ext1; exact succ_nsmul x.val m
  zsmul m x := m • x
  zsmul_zero' x := by ext1; exact zero_zsmul x.val
  zsmul_succ' m x := by ext1; exact SubNegMonoid.zsmul_succ' m x.val
  zsmul_neg' m x := by ext1; exact SubNegMonoid.zsmul_neg' m x.val
  neg_add_cancel x := by ext1; exact neg_add_cancel x.val
  add_comm x y := by ext1; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext1; exact sub_eq_add_neg x.val y.val

instance : Module ℝ (EnergyH10 hA hsym) where
  one_smul x := by ext1; exact one_smul ℝ x.val
  mul_smul c d x := by ext1; exact mul_smul c d x.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c x y := by ext1; exact smul_add c x.val y.val
  add_smul c d x := by ext1; exact add_smul c d x.val
  zero_smul x := by ext1; exact zero_smul ℝ x.val

variable (hA hsym) in
/-- `InnerProductSpace.Core` on `EnergyH10 hA hsym` with inner product `⟪x, y⟫_ℝ = ⟨A x, y⟩`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (EnergyH10 hA hsym) where
  inner x y := A x.val y.val
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact hsym y.val x.val
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact hA.apply_self_nonneg x.val
  add_left x y z := clm_map_add_apply (V := W1p0 volume Ω 2) A x.val y.val z.val
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    exact clm_map_smul_apply (V := W1p0 volume Ω 2) A r x.val y.val
  definite x hx := by
    ext1
    exact (hA.apply_self_eq_zero_iff x.val).mp hx

instance : NormedAddCommGroup (EnergyH10 hA hsym) := (innerCore hA hsym).toNormedAddCommGroup
instance : InnerProductSpace ℝ (EnergyH10 hA hsym) :=
  InnerProductSpace.ofCore (innerCore hA hsym).toCore

end Core

end EnergyH10

/-- Evaluation of the inner product on `EnergyH10 hA hsym`. -/
@[simp, grind =]
theorem energyH10_inner {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (x y : EnergyH10 hA hsym) : ⟪x, y⟫_ℝ = A x.val y.val := by rfl

/-- Evaluation of the norm on `EnergyH10 hA hsym`. -/
theorem energyH10_norm {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (x : EnergyH10 hA hsym) : ‖x‖ = operatorNorm A x.val :=
  (Real.sqrt_sq (norm_nonneg x)).symm.trans
    ((congrArg Real.sqrt (real_inner_self_eq_norm_sq x).symm).trans
      (operatorNorm_def A x.val).symm)

/-- Continuous linear isomorphism `EnergyH10 hA hsym ≃L[ℝ] W1p0 volume Ω 2` witnessing equivalence
between the `A`-induced energy norm and the standard `H¹₀(Ω)` Sobolev norm. -/
def energyH10EquivW1p0 {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    EnergyH10 hA hsym ≃L[ℝ] W1p0 volume Ω 2 :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      ({ toFun := EnergyH10.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        EnergyH10 hA hsym →ₗ[ℝ] W1p0 volume Ω 2)
      (Real.sqrt θ)⁻¹ fun x ↦ by
        change ‖x.val‖ ≤ (Real.sqrt θ)⁻¹ * ‖x‖
        rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA.1), energyH10_norm hA hsym x]
        exact sqrt_mul_norm_le_operatorNorm hA x.val)
    (LinearMap.mkContinuous
      ({ toFun := EnergyH10.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        W1p0 volume Ω 2 →ₗ[ℝ] EnergyH10 hA hsym)
      (Real.sqrt ‖A‖) fun u ↦ by
        change ‖(⟨u⟩ : EnergyH10 hA hsym)‖ ≤ Real.sqrt ‖A‖ * ‖u‖
        rw [energyH10_norm hA hsym ⟨u⟩]
        exact operatorNorm_le_sqrt_opNorm_mul_norm A u)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Forward evaluation of `energyH10EquivW1p0 hA hsym` extracts `x.val`. -/
@[simp, grind =]
theorem energyH10EquivW1p0_apply {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) (x : EnergyH10 hA hsym) :
    energyH10EquivW1p0 hA hsym x = x.val := by rfl

/-- Inverse evaluation of `energyH10EquivW1p0 hA hsym` wraps `u` as `⟨u⟩`. -/
@[simp, grind =]
theorem energyH10EquivW1p0_symm_apply {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) (u : W1p0 volume Ω 2) :
    (energyH10EquivW1p0 hA hsym).symm u = ⟨u⟩ := by rfl

/-- Completeness of the operator-induced Hilbert space `EnergyH10 hA hsym`. -/
instance instCompleteEnergyH10 {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    {hA : IsStronglyMonotoneWith θ A} {hsym : IsSymmetricOp A} :
    CompleteSpace (EnergyH10 hA hsym) :=
  completeSpace_of_continuousLinearEquiv (Y := W1p0 volume Ω 2) (energyH10EquivW1p0 hA hsym)

/-- Continuous linear `L²(Ω)`-value projection on `EnergyH10 hA hsym`, sending `x` to
`W1p.value (x.val : W1p volume Ω 2)`. -/
def energyH10ValueCLM {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    EnergyH10 hA hsym →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
    (energyH10EquivW1p0 hA hsym).toContinuousLinearMap

/-- Definitional unfolding of `energyH10ValueCLM`. -/
theorem energyH10ValueCLM_def {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    energyH10ValueCLM hA hsym =
      (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (energyH10EquivW1p0 hA hsym).toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `energyH10ValueCLM hA hsym x`. -/
@[simp, grind =]
theorem energyH10ValueCLM_apply {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) (x : EnergyH10 hA hsym) :
    energyH10ValueCLM hA hsym x = W1p.value (x.val : W1p volume Ω 2) :=
  W1p0.valueL_apply (mu := volume) (Omega := Ω) (p := 2) x.val

/-- Squared `L²(Ω)`–energy bound `‖energyH10ValueCLM hA hsym x‖² ≤ θ⁻¹ ‖x‖²`. -/
theorem norm_energyH10ValueCLM_sq_le {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) (x : EnergyH10 hA hsym) :
    ‖energyH10ValueCLM hA hsym x‖ ^ 2 ≤ θ⁻¹ * ‖x‖ ^ 2 := by
  rw [energyH10ValueCLM_apply hA hsym x, energyH10_norm hA hsym x]
  exact norm_value_sq_le_inv_mul_operatorNorm_sq hA x.val

/-- `L²(Ω)`–energy Poincaré bound `‖energyH10ValueCLM hA hsym x‖ ≤ (1 / √θ) ‖x‖`. -/
theorem norm_energyH10ValueCLM_le {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) (x : EnergyH10 hA hsym) :
    ‖energyH10ValueCLM hA hsym x‖ ≤ (1 / Real.sqrt θ) * ‖x‖ := by
  rw [energyH10ValueCLM_apply hA hsym x, energyH10_norm hA hsym x]
  exact norm_value_le_one_div_sqrt_mul_operatorNorm hA x.val

/-- Operator-norm bound `‖energyH10ValueCLM hA hsym‖ ≤ 1 / √θ`. -/
theorem norm_energyH10ValueCLM_opNorm_le {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    ‖energyH10ValueCLM hA hsym‖ ≤ 1 / Real.sqrt θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by have := hA.1; positivity)
    (norm_energyH10ValueCLM_le hA hsym)

/-- Continuous linear lift `L²(Ω) →L[ℝ] EnergyH10 hA hsym` sending `h ∈ L²(Ω)` to `A⁻¹ h` viewed
inside `EnergyH10 hA hsym`. -/
def energyH10L2Lift {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ] EnergyH10 hA hsym :=
  ((energyH10EquivW1p0 hA hsym).symm.toContinuousLinearMap.comp
    (operatorEquiv hA).symm.toContinuousLinearMap).comp (l2ToStrongDual Ω)

/-- Definitional unfolding of `energyH10L2Lift`. -/
theorem energyH10L2Lift_def {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A) :
    energyH10L2Lift hA hsym =
      ((energyH10EquivW1p0 hA hsym).symm.toContinuousLinearMap.comp
        (operatorEquiv hA).symm.toContinuousLinearMap).comp (l2ToStrongDual Ω) := by rfl

/-- Underlying `W1p0` element of `energyH10L2Lift hA hsym h`. -/
@[simp, grind =]
theorem val_energyH10L2Lift {θ : ℝ} {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (energyH10L2Lift hA hsym h).val = (operatorEquiv hA).symm (l2ToStrongDual Ω h) := by rfl

/-- Riesz/adjoint identity `⟪energyH10L2Lift hA hsym h, y⟫_A = ⟪h, y⟫_{L²(Ω)}`. -/
@[grind =]
theorem inner_energyH10L2Lift_left {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (y : EnergyH10 hA hsym) :
    ⟪energyH10L2Lift hA hsym h, y⟫_ℝ = ⟪h, energyH10ValueCLM hA hsym y⟫_ℝ :=
  (operatorEquiv_symm_l2ToStrongDual hA h y.val).trans
    (congrArg (inner ℝ h) (energyH10ValueCLM_apply hA hsym y).symm)

/-- Symmetric Riesz/adjoint identity `⟪y, energyH10L2Lift hA hsym h⟫_A = ⟪y, h⟫_{L²(Ω)}`. -/
@[grind =]
theorem inner_energyH10L2Lift_right {θ : ℝ}
    {A : W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)}
    (hA : IsStronglyMonotoneWith θ A) (hsym : IsSymmetricOp A)
    (y : EnergyH10 hA hsym)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪y, energyH10L2Lift hA hsym h⟫_ℝ = ⟪energyH10ValueCLM hA hsym y, h⟫_ℝ :=
  (real_inner_comm (energyH10L2Lift hA hsym h) y).trans
    ((inner_energyH10L2Lift_left hA hsym h y).trans
      (real_inner_comm (energyH10ValueCLM hA hsym y) h))

/-! #### Concrete operators and unit-ball counterexample in `ℝ³` -/

/-- The open Euclidean unit ball `B(0, 1) ⊆ ℝ³` as an element of
`Opens (EuclideanSpace ℝ (Fin 3))`. -/
def unitBall3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Underlying set of `unitBall3`. -/
@[simp, grind =]
theorem coe_unitBall3 :
    (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1 := by rfl

/-- Boundedness of `unitBall3`. -/
theorem isBounded_unitBall3 :
    Bornology.IsBounded (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [coe_unitBall3]
  exact Metric.isBounded_ball

/-- Nonemptiness of `unitBall3`. -/
theorem nonempty_unitBall3 :
    (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
  ⟨0, by rw [coe_unitBall3]; exact Metric.mem_ball_self zero_lt_one⟩

/-- Continuous linear Helmholtz Riesz operator `-Δ + Id : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)`. -/
def helmholtzOp (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2) :=
  (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω)).toContinuousLinearEquiv

/-- Definitional unfolding of `helmholtzOp`. -/
theorem helmholtzOp_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    helmholtzOp Ω =
      ((W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω)).toContinuousLinearEquiv :
        W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2)) := by rfl

/-- Evaluation of `helmholtzOp Ω u v` as the `H¹₀(Ω)` inner product `⟪u, v⟫_ℝ`. -/
@[simp, grind =]
theorem helmholtzOp_apply (u v : W1p0 volume Ω 2) :
    helmholtzOp Ω u v = ⟪u, v⟫_ℝ :=
  riesz_apply_inner (V := W1p0 volume Ω 2)
    (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω))
    (W1p0.helmholtzRieszₗᵢ_def (mu := volume) (Omega := Ω)) u v

/-- The Helmholtz Riesz operator `helmholtzOp Ω` (`-Δ + Id`) on `H¹₀(Ω)` is `1`-strongly
monotone. -/
theorem isStronglyMonotoneWith_helmholtz :
    IsStronglyMonotoneWith 1 (helmholtzOp Ω) :=
  riesz_isStronglyMonotone_one (V := W1p0 volume Ω 2)
    (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω))
    (W1p0.helmholtzRieszₗᵢ_def (mu := volume) (Omega := Ω))

/-- The Helmholtz Riesz operator `helmholtzOp Ω` on `H¹₀(Ω)` is symmetric. -/
theorem isSymmetricOp_helmholtz :
    IsSymmetricOp (helmholtzOp Ω) :=
  riesz_isSymmetric (V := W1p0 volume Ω 2)
    (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := Ω))
    (W1p0.helmholtzRieszₗᵢ_def (mu := volume) (Omega := Ω))

/-- On any slab-contained open domain `U ⊆ ℝ^{d+1}`, the Dirichlet Laplacian
`W1p0.dirichletLaplacianCLE hU` (`-Δ`) is `(1 + max(b - a, 0)²)⁻¹`-strongly monotone. -/
theorem isStronglyMonotoneWith_dirichletLaplacianCLE {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i : Fin (d + 1)} {a b : ℝ}
    (hU : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b) :
    IsStronglyMonotoneWith (1 + max (b - a) 0 ^ 2)⁻¹
      ((W1p0.dirichletLaplacianCLE hU :
        W1p0 volume U 2 ≃L[ℝ] StrongDual ℝ (W1p0 volume U 2)) :
        W1p0 volume U 2 →L[ℝ] StrongDual ℝ (W1p0 volume U 2)) :=
  ⟨inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)),
    fun u ↦ W1p0.mul_norm_sq_le_dirichletLaplacianCLE_self hU u⟩

/-- On any slab-contained open domain `U ⊆ ℝ^{d+1}`, the Dirichlet Laplacian
`W1p0.dirichletLaplacianCLE hU` is symmetric. -/
theorem isSymmetricOp_dirichletLaplacianCLE {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {i : Fin (d + 1)} {a b : ℝ}
    (hU : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b) :
    IsSymmetricOp
      ((W1p0.dirichletLaplacianCLE hU :
        W1p0 volume U 2 ≃L[ℝ] StrongDual ℝ (W1p0 volume U 2)) :
        W1p0 volume U 2 →L[ℝ] StrongDual ℝ (W1p0 volume U 2)) := fun u v ↦ by
  refine (W1p0.dirichletLaplacianCLE_apply hU u v).trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun x ↦
    real_inner_comm (W1p.gradient (v : W1p volume U 2) x)
      (W1p.gradient (u : W1p volume U 2) x))).trans ?_
  exact (W1p0.dirichletLaplacianCLE_apply hU v u).symm

/-- Concrete instantiation of `EnergyH10` for the Helmholtz Riesz operator on `B(0, 1) ⊆ ℝ³`. -/
abbrev unitBall3HelmholtzEnergyH10 :=
  EnergyH10 (Ω := unitBall3) isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz

/-- Non-vacuity witness: `unitBall3HelmholtzEnergyH10` is a nontrivial complete real Hilbert space
whose energy norm coincides with the `H¹₀(B(0, 1))` Sobolev norm. -/
theorem nontrivial_unitBall3HelmholtzEnergyH10 :
    Nontrivial unitBall3HelmholtzEnergyH10 ∧
      ∀ x : unitBall3HelmholtzEnergyH10, ‖x‖ = ‖(x.val : W1p volume unitBall3 2)‖ := by
  let hnt : Nontrivial (W1p0 volume unitBall3 2) :=
    W1p0.nontrivial_of_nonempty (mu := volume) (Omega := unitBall3) (p := 2) nonempty_unitBall3
  refine ⟨⟨⟨(@exists_ne (W1p0 volume unitBall3 2) hnt 0).choose⟩, 0, fun h ↦
    (@exists_ne (W1p0 volume unitBall3 2) hnt 0).choose_spec (congrArg EnergyH10.val h)⟩,
    fun x ↦ ?_⟩
  exact ((energyH10_norm isStronglyMonotoneWith_helmholtz isSymmetricOp_helmholtz x).trans
    (sqrt_riesz_self_eq_norm (V := W1p0 volume unitBall3 2)
      (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := unitBall3))
      (W1p0.helmholtzRieszₗᵢ_def (mu := volume) (Omega := unitBall3)) x.val)).trans
    (Submodule.norm_coe x.val)

private lemma dirichlet_grad_sq_le_norm_sq (w : W1p0 volume unitBall3 2) :
    ‖W1p.gradient (w : W1p volume unitBall3 2)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [← Submodule.norm_coe w]
  exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le (w : W1p volume unitBall3 2)) 2

/-- **Counterexample to the inverted `√θ` Poincaré scaling on `B(0, 1) ⊆ ℝ³`**: there exist `θ > 0`,
a symmetric `θ`-strongly monotone continuous linear operator
`A : H¹₀(B(0, 1)) →L[ℝ] H⁻¹(B(0, 1))` (which is also `θ`-coercive with respect to `‖∇u‖_{L²}²`),
and `u ∈ H¹₀(B(0, 1))` such that `‖u‖_{L²(B(0, 1))} ≤ √θ |u|_A` fails. -/
theorem not_forall_l2Norm_le_sqrt_mul_operatorNorm_ball3 :
    ∃ (θ : ℝ) (A : W1p0 volume unitBall3 2 →L[ℝ] StrongDual ℝ (W1p0 volume unitBall3 2))
      (u : W1p0 volume unitBall3 2),
      IsStronglyMonotoneWith θ A ∧
      IsSymmetricOp A ∧
      (∀ w : W1p0 volume unitBall3 2,
        θ * ‖W1p.gradient (w : W1p volume unitBall3 2)‖ ^ 2 ≤ A w w) ∧
      ¬ (‖W1p.value (u : W1p volume unitBall3 2)‖ ≤ Real.sqrt θ * operatorNorm A u) := by
  let hex :=
    W1p0.exists_value_ne_zero (mu := volume) (Omega := unitBall3) (p := 2) nonempty_unitBall3
  let u : W1p0 volume unitBall3 2 := hex.choose
  have hu_val : W1p.value (u : W1p volume unitBall3 2) ≠ 0 := hex.choose_spec
  let hce := abstract_scaled_riesz_counterexample
    (V := W1p0 volume unitBall3 2)
    (H := Lp ℝ 2 (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))))
    (G := Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))))
    (W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := unitBall3))
    (W1p0.helmholtzRieszₗᵢ_def (mu := volume) (Omega := unitBall3))
    (fun w ↦ W1p.value (w : W1p volume unitBall3 2))
    (fun w ↦ W1p.gradient (w : W1p volume unitBall3 2))
    (fun w ↦ Submodule.norm_coe w ▸ W1p.norm_value_le (w : W1p volume unitBall3 2))
    dirichlet_grad_sq_le_norm_sq
    hu_val
  exact ⟨hce.choose, hce.choose_spec.choose, u,
    hce.choose_spec.choose_spec.1,
    hce.choose_spec.choose_spec.2.1,
    hce.choose_spec.choose_spec.2.2.1,
    hce.choose_spec.choose_spec.2.2.2⟩

end EllipticOperator

end Papers.arxiv_2311_15552
