module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Regular.Basic
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.Algebra.Ring.GeomSum

/-!
# Symmetric $(\sigma,\tau)$-derivations and regular pairs

This file formalizes Section 2 of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918).

## Main declarations

* `TwistedBimodule`: the $(\sigma,\tau)$-twisted bimodule $M_{(\sigma,\tau)}$ with left action
  $a \cdot x = \sigma(a) \cdot x$ and right action $x \cdot a = x \cdot \tau(a)$.
* `SigmaTauDerivation`: a $K$-linear $(\sigma,\tau)$-derivation $X : A \to M$ satisfying
  $X(fg) = \sigma(f) \cdot X(g) + X(f) \cdot \tau(g)$, canonically equivalent to
  `TauCeti.BimoduleDerivation K A (TwistedBimodule σ τ M)`.
* Center bimodule structure on `SigmaTauDerivation K A A σ τ` over `Subalgebra.center K A`
  (Proposition 2.2), and `Module A` when `A` is commutative.
* `SigmaTauDerivation.innerDerivation`, `SigmaTauDerivation.IsInner`,
  `SigmaTauDerivation.innerSubmodule`: inner $(\sigma,\tau)$-derivations (Definition 2.3).
* `SigmaTauDerivation.IsSymmetric`, `isSymmetric_of_commRing`, `deltaDerivation`,
  `dilationAlgHom`, `jacksonDerivation`, `isSymmetric_innerDerivation_of_comm`: symmetric
  $(\sigma,\tau)$-derivations, the Jackson derivative example, and Proposition 2.5.
* `deltaMap`, `IsRegularPair`, `IsStronglyRegularPair`, `shiftAlgHom`: regular and strongly
  regular pairs of algebra endomorphisms (Definition 2.6) with polynomial examples.
* `SigmaTauDerivation.IsSymmetric.mul_delta_eq_delta_mul`,
  `existsUnique_inner_comm_of_stronglyRegular`, `isInner_of_stronglyRegular`: Lemma 2.7,
  Proposition 2.8, and Corollary 2.9 showing every symmetric $(\sigma,\tau)$-derivation for a
  strongly regular pair is inner.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MulOpposite

namespace Papers.arxiv_2304_08918

universe u v w

/-! ### Twisted bimodule $M_{(\sigma,\tau)}$ -/

/-- The $(\sigma,\tau)$-twisted $A$-bimodule $M_{(\sigma,\tau)}$ with underlying additive group
`M`, left action `a • x = σ a • x`, and right action `op a • x = op (τ a) • x`. -/
structure TwistedBimodule {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (σ τ : A →ₐ[K] A) (M : Type*) where
  of ::
  /-- The underlying element of `M`. -/
  toM : M

namespace TwistedBimodule

section Basic
variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {σ τ : A →ₐ[K] A} {M : Type*}

/-- Two elements of `TwistedBimodule σ τ M` are equal iff their underlying elements in `M` are
equal. -/
@[ext]
theorem ext {x y : TwistedBimodule σ τ M} (h : x.toM = y.toM) : x = y := by
  cases x
  cases y
  congr

/-- Wrapping and unwrapping recovers the element of `M`. -/
@[simp]
theorem toM_of (m : M) : (of m : TwistedBimodule σ τ M).toM = m := rfl

/-- Unwrapping and wrapping recovers the element of `TwistedBimodule σ τ M`. -/
@[simp]
theorem of_toM (x : TwistedBimodule σ τ M) : of x.toM = x := rfl

instance instZero [Zero M] : Zero (TwistedBimodule σ τ M) := ⟨of 0⟩

instance instInhabited [Inhabited M] : Inhabited (TwistedBimodule σ τ M) := ⟨of default⟩

instance instAdd [Add M] : Add (TwistedBimodule σ τ M) :=
  ⟨fun x y ↦ of (x.toM + y.toM)⟩

instance instNeg [Neg M] : Neg (TwistedBimodule σ τ M) :=
  ⟨fun x ↦ of (-x.toM)⟩

instance instSub [Sub M] : Sub (TwistedBimodule σ τ M) :=
  ⟨fun x y ↦ of (x.toM - y.toM)⟩

/-- Unwrapping the zero element gives `0`. -/
@[simp]
theorem toM_zero [Zero M] : (0 : TwistedBimodule σ τ M).toM = 0 := rfl

/-- Unwrapping a sum gives the sum of underlying elements. -/
@[simp]
theorem toM_add [Add M] (x y : TwistedBimodule σ τ M) :
    (x + y).toM = x.toM + y.toM := rfl

/-- Unwrapping a negation gives the negation of the underlying element. -/
@[simp]
theorem toM_neg [Neg M] (x : TwistedBimodule σ τ M) :
    (-x).toM = -x.toM := rfl

/-- Unwrapping a difference gives the difference of underlying elements. -/
@[simp]
theorem toM_sub [Sub M] (x y : TwistedBimodule σ τ M) :
    (x - y).toM = x.toM - y.toM := rfl

instance instAddCommMonoid [AddCommMonoid M] :
    AddCommMonoid (TwistedBimodule σ τ M) where
  add := (· + ·)
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero := 0
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := of (n • x.toM)
  nsmul_zero _ := by ext; exact AddMonoid.nsmul_zero _
  nsmul_succ _ _ := by ext; exact AddMonoid.nsmul_succ _ _
  add_comm _ _ := by ext; exact add_comm _ _

instance instAddCommGroup [AddCommGroup M] :
    AddCommGroup (TwistedBimodule σ τ M) where
  __ := instAddCommMonoid
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul z x := of (z • x.toM)
  zsmul_zero' _ := by ext; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _

instance instSMulLeft [SMul A M] : SMul A (TwistedBimodule σ τ M) :=
  ⟨fun a x ↦ of (σ a • x.toM)⟩

/-- Unwrapping a left `A`-scalar multiple applies `σ`. -/
@[simp]
theorem toM_smul_left [SMul A M] (a : A) (x : TwistedBimodule σ τ M) :
    (a • x).toM = σ a • x.toM := rfl

instance instSMulRight [SMul Aᵐᵒᵖ M] : SMul Aᵐᵒᵖ (TwistedBimodule σ τ M) :=
  ⟨fun a x ↦ of (op (τ a.unop) • x.toM)⟩

/-- Unwrapping a right `Aᵐᵒᵖ`-scalar multiple applies `τ`. -/
@[simp]
theorem toM_smul_right [SMul Aᵐᵒᵖ M] (a : Aᵐᵒᵖ) (x : TwistedBimodule σ τ M) :
    (a • x).toM = op (τ a.unop) • x.toM := rfl

/-- Unwrapping an `op a`-scalar multiple applies `op (τ a)`. -/
theorem toM_op_smul [SMul Aᵐᵒᵖ M] (a : A) (x : TwistedBimodule σ τ M) :
    (op a • x).toM = op (τ a) • x.toM := rfl

instance instSMulGround [SMul K M] : SMul K (TwistedBimodule σ τ M) :=
  ⟨fun r x ↦ of (r • x.toM)⟩

/-- Unwrapping a ground `K`-scalar multiple preserves the scalar. -/
@[simp]
theorem toM_smul_ground [SMul K M] (r : K) (x : TwistedBimodule σ τ M) :
    (r • x).toM = r • x.toM := rfl

end Basic

section Modules
variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {σ τ : A →ₐ[K] A} {M : Type*} [AddCommMonoid M]

instance instModuleLeft [Module A M] : Module A (TwistedBimodule σ τ M) where
  smul := (· • ·)
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp [smul_add]
  add_smul a b x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

instance instModuleRight [Module Aᵐᵒᵖ M] : Module Aᵐᵒᵖ (TwistedBimodule σ τ M) where
  smul := (· • ·)
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp [smul_add]
  add_smul a b x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

instance instModuleGround [Module K M] : Module K (TwistedBimodule σ τ M) where
  smul := (· • ·)
  one_smul x := by ext; exact one_smul K x.toM
  mul_smul r s x := by ext; exact mul_smul r s x.toM
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r x.toM y.toM
  add_smul r s x := by ext; exact add_smul r s x.toM
  zero_smul x := by ext; exact zero_smul K x.toM

instance instSMulCommClass [SMul A M] [SMul Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    SMulCommClass A Aᵐᵒᵖ (TwistedBimodule σ τ M) where
  smul_comm a b x := by
    ext
    simp only [toM_smul_left, toM_smul_right, smul_comm]

instance instIsScalarTowerGroundLeft [SMul K M] [SMul A M] [IsScalarTower K A M] :
    IsScalarTower K A (TwistedBimodule σ τ M) where
  smul_assoc r a x := by
    ext
    simp only [toM_smul_left, toM_smul_ground, map_smul, smul_assoc]

instance instIsScalarTowerGroundRight [SMul K M] [SMul Aᵐᵒᵖ M] [IsScalarTower K Aᵐᵒᵖ M] :
    IsScalarTower K Aᵐᵒᵖ (TwistedBimodule σ τ M) where
  smul_assoc r a x := by
    ext
    simp only [toM_smul_right, toM_smul_ground, unop_smul, map_smul, op_smul, smul_assoc]

variable (σ τ) in
/-- Canonical `K`-linear equivalence between `TwistedBimodule σ τ M` and `M`. -/
def toMLinearEquiv [Module K M] : TwistedBimodule σ τ M ≃ₗ[K] M where
  toFun x := x.toM
  invFun m := of m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `toMLinearEquiv` returns `toM`. -/
@[simp]
theorem toMLinearEquiv_apply [Module K M] (x : TwistedBimodule σ τ M) :
    toMLinearEquiv σ τ x = x.toM := by rfl

/-- Applying the inverse of `toMLinearEquiv` wraps in `TwistedBimodule.of`. -/
@[simp]
theorem toMLinearEquiv_symm_apply [Module K M] (m : M) :
    (toMLinearEquiv σ τ).symm m = of m := by rfl

end Modules

end TwistedBimodule

/-! ### $(\sigma,\tau)$-derivations (Definition 2.1) -/

/-- A $K$-linear $(\sigma,\tau)$-derivation `X : A → M` into an $A$-bimodule `M`, satisfying
`X (f * g) = σ f • X g + op (τ g) • X f` for all `f, g : A` (Definition 2.1). -/
structure SigmaTauDerivation (K A M : Type*) [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
    (σ τ : A →ₐ[K] A) extends A →ₗ[K] M where
  /-- The $(\sigma,\tau)$-twisted Leibniz rule. -/
  protected leibniz' (f g : A) :
    toLinearMap (f * g) = σ f • toLinearMap g + op (τ g) • toLinearMap f

namespace SigmaTauDerivation

section Basic
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommMonoid M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

instance instFunLike : FunLike (SigmaTauDerivation K A M σ τ) A M where
  coe X := X.toLinearMap
  coe_injective X Y h := by
    cases X with
    | mk x hx =>
      cases Y with
      | mk y hy =>
        congr
        exact LinearMap.ext fun a ↦ congrFun h a

instance instAddMonoidHomClass : AddMonoidHomClass (SigmaTauDerivation K A M σ τ) A M where
  map_add X := X.toLinearMap.map_add
  map_zero X := X.toLinearMap.map_zero

instance instCoeOutLinearMap : CoeOut (SigmaTauDerivation K A M σ τ) (A →ₗ[K] M) :=
  ⟨fun X ↦ X.toLinearMap⟩

/-- Coercion to `A →ₗ[K] M` preserves the underlying function. -/
@[simp]
theorem coe_toLinearMap (X : SigmaTauDerivation K A M σ τ) :
    ⇑(X : A →ₗ[K] M) = X := rfl

/-- Applying `X.toLinearMap` equals applying `X`. -/
@[simp]
theorem toLinearMap_apply (X : SigmaTauDerivation K A M σ τ) (f : A) :
    X.toLinearMap f = X f := rfl

/-- Two $(\sigma,\tau)$-derivations are equal when they agree pointwise. -/
@[ext]
theorem ext {X Y : SigmaTauDerivation K A M σ τ} (h : ∀ f, X f = Y f) : X = Y :=
  DFunLike.ext X Y h

/-- The $(\sigma,\tau)$-Leibniz rule for `SigmaTauDerivation`. -/
@[simp]
theorem leibniz (X : SigmaTauDerivation K A M σ τ) (f g : A) :
    X (f * g) = σ f • X g + op (τ g) • X f :=
  X.leibniz' f g

/-- The $(\sigma,\tau)$-Leibniz rule for self-valued derivations `A → A`. -/
theorem leibniz_self {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A A σ τ) (f g : A) :
    X (f * g) = σ f * X g + X f * τ g := by
  simpa only [smul_eq_mul, op_smul_eq_mul] using X.leibniz f g

/-- A $(\sigma,\tau)$-derivation is $K$-linear. -/
@[simp]
theorem map_smul (X : SigmaTauDerivation K A M σ τ) (r : K) (f : A) :
    X (r • f) = r • X f :=
  X.toLinearMap.map_smul r f

end Basic

section BasicGroup
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

/-- A $(\sigma,\tau)$-derivation into an additive group vanishes at `1`. -/
@[simp]
theorem map_one (X : SigmaTauDerivation K A M σ τ) : X 1 = 0 := by
  have h := X.leibniz 1 1
  rw [mul_one, _root_.map_one σ, _root_.map_one τ, one_smul, op_one, one_smul] at h
  exact left_eq_add.mp h

/-- A $(\sigma,\tau)$-derivation into an additive group vanishes on scalars from `K`. -/
@[simp]
theorem map_algebraMap (X : SigmaTauDerivation K A M σ τ) (r : K) :
    X (algebraMap K A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_zero]

end BasicGroup

section BimoduleBridge
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

/-- Convert a $(\sigma,\tau)$-derivation `X : A → M` into an ordinary bimodule derivation
`A → TwistedBimodule σ τ M`. -/
def toBimoduleDerivation (X : SigmaTauDerivation K A M σ τ) :
    TauCeti.BimoduleDerivation K A (TwistedBimodule σ τ M) where
  toLinearMap := (TwistedBimodule.toMLinearEquiv σ τ).symm.toLinearMap.comp X.toLinearMap
  map_one_eq_zero' := by
    ext
    simp
  leibniz' f g := by
    ext
    simp

/-- Evaluating `toBimoduleDerivation X` wraps `X f` in `TwistedBimodule.of`. -/
@[simp]
theorem toBimoduleDerivation_apply (X : SigmaTauDerivation K A M σ τ) (f : A) :
    (toBimoduleDerivation X f).toM = X f := by rfl

/-- Convert a bimodule derivation `A → TwistedBimodule σ τ M` back into a
$(\sigma,\tau)$-derivation `A → M`. -/
def ofBimoduleDerivation
    (D : TauCeti.BimoduleDerivation K A (TwistedBimodule σ τ M)) :
    SigmaTauDerivation K A M σ τ where
  toLinearMap := (TwistedBimodule.toMLinearEquiv σ τ).toLinearMap.comp D.toLinearMap
  leibniz' f g := by
    have h := congrArg TwistedBimodule.toM (D.leibniz f g)
    simp at h ⊢

/-- Evaluating `ofBimoduleDerivation D` unwraps `D f`. -/
@[simp]
theorem ofBimoduleDerivation_apply
    (D : TauCeti.BimoduleDerivation K A (TwistedBimodule σ τ M)) (f : A) :
    ofBimoduleDerivation D f = (D f).toM := by rfl

/-- Left inverse for the correspondence with `TauCeti.BimoduleDerivation`. -/
@[simp]
theorem ofBimoduleDerivation_toBimoduleDerivation (X : SigmaTauDerivation K A M σ τ) :
    ofBimoduleDerivation (toBimoduleDerivation X) = X := by
  ext f
  rfl

/-- Right inverse for the correspondence with `TauCeti.BimoduleDerivation`. -/
@[simp]
theorem toBimoduleDerivation_ofBimoduleDerivation
    (D : TauCeti.BimoduleDerivation K A (TwistedBimodule σ τ M)) :
    toBimoduleDerivation (ofBimoduleDerivation D) = D := by
  ext f
  simp

/-- `toBimoduleDerivation` is a bijection between `SigmaTauDerivation K A M σ τ` and
`TauCeti.BimoduleDerivation K A (TwistedBimodule σ τ M)`. -/
theorem toBimoduleDerivation_bijective :
    Function.Bijective (toBimoduleDerivation (K := K) (A := A) (M := M) (σ := σ) (τ := τ)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ofBimoduleDerivation,
     ofBimoduleDerivation_toBimoduleDerivation,
     toBimoduleDerivation_ofBimoduleDerivation⟩

end BimoduleBridge

section AddCommMonoid
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommMonoid M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

instance instZero : Zero (SigmaTauDerivation K A M σ τ) :=
  ⟨{ toLinearMap := 0, leibniz' := fun _ _ ↦ by simp }⟩

instance instIsZeroApply : IsZeroApply (SigmaTauDerivation K A M σ τ) where

instance instInhabited : Inhabited (SigmaTauDerivation K A M σ τ) := ⟨0⟩

/-- The underlying linear map of `0` is `0`. -/
@[simp]
theorem coe_zero_toLinearMap : (0 : SigmaTauDerivation K A M σ τ).toLinearMap = 0 := rfl

instance instAdd : Add (SigmaTauDerivation K A M σ τ) :=
  ⟨fun X Y ↦
    { toLinearMap := X.toLinearMap + Y.toLinearMap
      leibniz' := fun f g ↦ by
        simp only [LinearMap.add_apply, toLinearMap_apply, leibniz, smul_add, add_add_add_comm] }⟩

instance instIsAddApply : IsAddApply (SigmaTauDerivation K A M σ τ) where

/-- The underlying linear map of a sum is the sum of the underlying linear maps. -/
@[simp]
theorem coe_add_toLinearMap (X Y : SigmaTauDerivation K A M σ τ) :
    (X + Y).toLinearMap = X.toLinearMap + Y.toLinearMap := rfl

section Scalar
variable {R : Type*} [Monoid R] [DistribMulAction R M] [SMulCommClass K R M]
  [SMulCommClass R A M] [SMulCommClass R Aᵐᵒᵖ M]

instance instSMul : SMul R (SigmaTauDerivation K A M σ τ) :=
  ⟨fun r X ↦
    { toLinearMap := r • X.toLinearMap
      leibniz' := fun f g ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, leibniz, smul_add,
          smul_comm r (_ : A) (_ : M), smul_comm r (op (τ g)) (_ : M)] }⟩

instance instIsSMulApply : IsSMulApply R (SigmaTauDerivation K A M σ τ) where

/-- The underlying linear map of a scaled derivation is the scaled linear map. -/
@[simp]
theorem coe_smul_toLinearMap (r : R) (X : SigmaTauDerivation K A M σ τ) :
    (r • X).toLinearMap = r • X.toLinearMap := rfl

end Scalar

instance instAddCommMonoid : AddCommMonoid (SigmaTauDerivation K A M σ τ) :=
  fast_instance% FunLike.addCommMonoid

section ModuleInstances
variable {R : Type*} [Semiring R] [Module R M] [SMulCommClass K R M]
  [SMulCommClass R A M] [SMulCommClass R Aᵐᵒᵖ M]

instance instModule : Module R (SigmaTauDerivation K A M σ τ) :=
  fast_instance% FunLike.module

instance instIsScalarTower {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass K S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] [SMul S R] [IsScalarTower S R M] :
    IsScalarTower S R (SigmaTauDerivation K A M σ τ) where
  smul_assoc s r X := ext fun a ↦ smul_assoc s r (X a)

variable (R) in
/-- The forgetful `R`-linear embedding sending a $(\sigma,\tau)$-derivation to its underlying
$K$-linear map. -/
def toLinearMapHom : SigmaTauDerivation K A M σ τ →ₗ[R] (A →ₗ[K] M) where
  toFun X := X.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `toLinearMapHom`. -/
theorem toLinearMapHom_def (X : SigmaTauDerivation K A M σ τ) :
    toLinearMapHom R X = X.toLinearMap := by rfl

/-- Evaluating `toLinearMapHom` returns the underlying linear map. -/
@[simp]
theorem toLinearMapHom_apply (X : SigmaTauDerivation K A M σ τ) :
    toLinearMapHom R X = X.toLinearMap := by rfl

/-- `toLinearMapHom` is injective. -/
theorem toLinearMapHom_injective :
    Function.Injective (toLinearMapHom (K := K) (A := A) (M := M) (σ := σ) (τ := τ) R) :=
  fun _ _ h ↦ ext fun a ↦ congrFun (congrArg DFunLike.coe h) a

end ModuleInstances

section GroundModule
variable [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]

omit [Module Aᵐᵒᵖ M] [IsScalarTower K Aᵐᵒᵖ M] in
private theorem smul_comm_ground_left (r : K) (a : A) (m : M) :
    r • (a • m) = a • (r • m) := by
  calc r • (a • m)
      = (r • a) • m := (smul_assoc r a m).symm
    _ = (algebraMap K A r * a) • m := by rw [Algebra.smul_def]
    _ = (a * algebraMap K A r) • m := by rw [Algebra.commutes]
    _ = a • (algebraMap K A r • m) := mul_smul _ _ _
    _ = a • (r • m) := by rw [algebraMap_smul]

omit [Module A M] [IsScalarTower K A M] in
private theorem smul_comm_ground_right (r : K) (a : Aᵐᵒᵖ) (m : M) :
    r • (a • m) = a • (r • m) := by
  calc r • (a • m)
      = (r • a) • m := (smul_assoc r a m).symm
    _ = (algebraMap K Aᵐᵒᵖ r * a) • m := by rw [Algebra.smul_def]
    _ = (a * algebraMap K Aᵐᵒᵖ r) • m := by rw [Algebra.commutes]
    _ = a • (algebraMap K Aᵐᵒᵖ r • m) := mul_smul _ _ _
    _ = a • (r • m) := by rw [algebraMap_smul]

variable (K A M σ τ) in
/-- The subspace of `A →ₗ[K] M` consisting of $(\sigma,\tau)$-derivations. -/
def toLinearMapSubmodule : Submodule K (A →ₗ[K] M) where
  carrier := { φ : A →ₗ[K] M | ∀ f g : A, φ (f * g) = σ f • φ g + op (τ g) • φ f }
  zero_mem' _ _ := by simp
  add_mem' {φ ψ} hφ hψ f g := by
    simp only [LinearMap.add_apply, hφ f g, hψ f g, smul_add, add_add_add_comm]
  smul_mem' r {φ} hφ f g := by
    simp only [LinearMap.smul_apply, hφ f g, smul_add, smul_comm_ground_left]

/-- Membership in `toLinearMapSubmodule` characterizes the $(\sigma,\tau)$-Leibniz rule. -/
@[simp]
theorem mem_toLinearMapSubmodule_iff (φ : A →ₗ[K] M) :
    φ ∈ toLinearMapSubmodule K A M σ τ ↔
      ∀ f g : A, φ (f * g) = σ f • φ g + op (τ g) • φ f := Iff.rfl

end GroundModule

end AddCommMonoid

section AddCommGroup
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

instance instNeg : Neg (SigmaTauDerivation K A M σ τ) :=
  ⟨fun X ↦
    { toLinearMap := -X.toLinearMap
      leibniz' := fun f g ↦ by
        simp only [LinearMap.neg_apply, toLinearMap_apply, leibniz, smul_neg, neg_add_rev,
          add_comm] }⟩

instance instIsNegApply : IsNegApply (SigmaTauDerivation K A M σ τ) where

/-- The underlying linear map of `-X` is `-X.toLinearMap`. -/
@[simp]
theorem coe_neg_toLinearMap (X : SigmaTauDerivation K A M σ τ) :
    (-X).toLinearMap = -X.toLinearMap := rfl

instance instSub : Sub (SigmaTauDerivation K A M σ τ) :=
  ⟨fun X Y ↦
    { toLinearMap := X.toLinearMap - Y.toLinearMap
      leibniz' := fun f g ↦ by
        simp only [LinearMap.sub_apply, toLinearMap_apply, leibniz, smul_sub,
          add_sub_add_comm] }⟩

instance instIsSubApply : IsSubApply (SigmaTauDerivation K A M σ τ) where

/-- The underlying linear map of `X - Y` is `X.toLinearMap - Y.toLinearMap`. -/
@[simp]
theorem coe_sub_toLinearMap (X Y : SigmaTauDerivation K A M σ τ) :
    (X - Y).toLinearMap = X.toLinearMap - Y.toLinearMap := rfl

instance instAddCommGroup : AddCommGroup (SigmaTauDerivation K A M σ τ) :=
  fast_instance% FunLike.addCommGroup

end AddCommGroup

/-! ### Center $Z(A)$-bimodule structure on $\mathrm{Der}_{(\sigma,\tau)}(A)$ (Prop. 2.2) -/

section CenterBimodule
variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {σ τ : A →ₐ[K] A}

instance instSMulCenter :
    SMul (Subalgebra.center K A) (SigmaTauDerivation K A A σ τ) :=
  ⟨fun f X ↦
    { toLinearMap :=
        { toFun := fun a ↦ (f : A) * X a
          map_add' := fun a b ↦ by rw [map_add, mul_add]
          map_smul' := fun r a ↦ by
            simp only [map_smul, RingHom.id_apply, Algebra.mul_smul_comm] }
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, leibniz_self, mul_add, smul_eq_mul,
          op_smul_eq_mul]
        have hf : (f : A) * σ a = σ a * (f : A) :=
          (Subalgebra.mem_center_iff.mp f.2 (σ a)).symm
        simp only [← mul_assoc, hf] }⟩

/-- Left `Subalgebra.center K A`-action acts by left multiplication on values. -/
@[simp]
theorem smul_center_apply (f : Subalgebra.center K A) (X : SigmaTauDerivation K A A σ τ)
    (a : A) : (f • X) a = (f : A) * X a := rfl

instance instModuleCenter :
    Module (Subalgebra.center K A) (SigmaTauDerivation K A A σ τ) where
  one_smul X := ext fun a ↦ by
    change ((1 : Subalgebra.center K A) : A) * X a = X a
    simp
  mul_smul f g X := ext fun a ↦ by
    change ((f * g : Subalgebra.center K A) : A) * X a = (f : A) * ((g : A) * X a)
    simp [mul_assoc]
  smul_zero f := ext fun a ↦ by
    change (f : A) * (0 : SigmaTauDerivation K A A σ τ) a = 0
    simp
  smul_add f X Y := ext fun a ↦ by
    change (f : A) * (X a + Y a) = (f : A) * X a + (f : A) * Y a
    exact mul_add _ _ _
  add_smul f g X := ext fun a ↦ by
    change ((f + g : Subalgebra.center K A) : A) * X a = (f : A) * X a + (g : A) * X a
    exact add_mul _ _ _
  zero_smul X := ext fun a ↦ by
    change ((0 : Subalgebra.center K A) : A) * X a = 0
    simp

instance instSMulCenterOp :
    SMul (Subalgebra.center K A)ᵐᵒᵖ (SigmaTauDerivation K A A σ τ) :=
  ⟨fun f X ↦
    { toLinearMap :=
        { toFun := fun a ↦ X a * (f.unop : A)
          map_add' := fun a b ↦ by rw [map_add, add_mul]
          map_smul' := fun r a ↦ by
            simp only [map_smul, RingHom.id_apply, Algebra.smul_mul_assoc] }
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, leibniz_self, add_mul, smul_eq_mul,
          op_smul_eq_mul]
        have hf : τ b * (f.unop : A) = (f.unop : A) * τ b :=
          Subalgebra.mem_center_iff.mp f.unop.2 (τ b)
        simp only [mul_assoc, hf] }⟩

/-- Right `(Subalgebra.center K A)ᵐᵒᵖ`-action acts by right multiplication on values. -/
@[simp]
theorem smul_centerOp_apply (f : (Subalgebra.center K A)ᵐᵒᵖ)
    (X : SigmaTauDerivation K A A σ τ) (a : A) :
    (f • X) a = X a * (f.unop : A) := rfl

/-- Evaluating `op f • X` gives `X a * (f : A)`. -/
theorem op_smul_center_apply (f : Subalgebra.center K A)
    (X : SigmaTauDerivation K A A σ τ) (a : A) :
    (op f • X) a = X a * (f : A) := rfl

instance instModuleCenterOp :
    Module (Subalgebra.center K A)ᵐᵒᵖ (SigmaTauDerivation K A A σ τ) where
  one_smul X := ext fun a ↦ by
    change X a * ((1 : Subalgebra.center K A) : A) = X a
    simp
  mul_smul f g X := ext fun a ↦ by
    change X a * ((f * g).unop : A) = (X a * (g.unop : A)) * (f.unop : A)
    simp [mul_assoc]
  smul_zero f := ext fun a ↦ by
    change (0 : SigmaTauDerivation K A A σ τ) a * (f.unop : A) = 0
    simp
  smul_add f X Y := ext fun a ↦ by
    change (X a + Y a) * (f.unop : A) = X a * (f.unop : A) + Y a * (f.unop : A)
    exact add_mul _ _ _
  add_smul f g X := ext fun a ↦ by
    change X a * ((f.unop : A) + (g.unop : A)) = X a * (f.unop : A) + X a * (g.unop : A)
    exact mul_add _ _ _
  zero_smul X := ext fun a ↦ by
    change X a * ((0 : Subalgebra.center K A) : A) = 0
    simp

instance instSMulCommClassCenter :
    SMulCommClass (Subalgebra.center K A) (Subalgebra.center K A)ᵐᵒᵖ
      (SigmaTauDerivation K A A σ τ) where
  smul_comm f g X := ext fun a ↦ by
    change (f : A) * (X a * (g.unop : A)) = ((f : A) * X a) * (g.unop : A)
    exact (mul_assoc _ _ _).symm

instance instIsScalarTowerGroundCenter :
    IsScalarTower K (Subalgebra.center K A) (SigmaTauDerivation K A A σ τ) where
  smul_assoc r f X := ext fun a ↦ by
    change ((r • f : Subalgebra.center K A) : A) * X a = r • ((f : A) * X a)
    rw [SetLike.val_smul, Algebra.smul_mul_assoc]

instance instIsScalarTowerGroundCenterOp :
    IsScalarTower K (Subalgebra.center K A)ᵐᵒᵖ (SigmaTauDerivation K A A σ τ) where
  smul_assoc r f X := ext fun a ↦ by
    change X a * ((r • f).unop : A) = r • (X a * (f.unop : A))
    rw [unop_smul, SetLike.val_smul, Algebra.mul_smul_comm]

end CenterBimodule

section CommSelfModule
variable {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
  {σ τ : A →ₐ[K] A}

/-- Over a commutative algebra `A`, `A` acts pointwise by multiplication on
`SigmaTauDerivation K A A σ τ`. -/
@[simp]
theorem smul_selfComm_apply (f : A) (X : SigmaTauDerivation K A A σ τ) (a : A) :
    (f • X) a = f * X a := rfl

end CommSelfModule

/-! ### Inner $(\sigma,\tau)$-derivations (Definition 2.3) -/

section Inner
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The inner $(\sigma,\tau)$-derivation associated to `m₀ : M`, sending `f` to
`op (τ f) • m₀ - σ f • m₀` (Definition 2.3). -/
def innerDerivation (σ τ : A →ₐ[K] A) (m₀ : M) : SigmaTauDerivation K A M σ τ where
  toLinearMap :=
    { toFun := fun f ↦ op (τ f) • m₀ - σ f • m₀
      map_add' := fun f g ↦ by
        simp only [map_add, op_add, add_smul]
        abel
      map_smul' := fun r f ↦ by
        rw [_root_.map_smul τ r f, _root_.map_smul σ r f, op_smul, smul_assoc, smul_assoc,
          RingHom.id_apply, smul_sub] }
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, op_mul, mul_smul, smul_sub,
      smul_comm (σ f) (op (τ g)) m₀]
    abel

/-- Evaluating `innerDerivation σ τ m₀` at `f`. -/
@[simp]
theorem innerDerivation_apply (σ τ : A →ₐ[K] A) (m₀ : M) (f : A) :
    innerDerivation σ τ m₀ f = op (τ f) • m₀ - σ f • m₀ := by rfl

/-- A $(\sigma,\tau)$-derivation is *inner* if it equals `innerDerivation σ τ m₀` for some
`m₀ : M` (Definition 2.3). -/
def IsInner {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A M σ τ) : Prop :=
  ∃ m₀ : M, X = innerDerivation σ τ m₀

/-- Definitional unfolding of `IsInner`. -/
theorem isInner_def {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A M σ τ) :
    X.IsInner ↔ ∃ m₀ : M, X = innerDerivation σ τ m₀ := Iff.rfl

/-- Characterization of `IsInner`. -/
@[simp]
theorem isInner_iff {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A M σ τ) :
    X.IsInner ↔ ∃ m₀ : M, X = innerDerivation σ τ m₀ := Iff.rfl

/-- The `K`-linear map `m₀ ↦ innerDerivation σ τ m₀`. -/
def innerDerivationLinearMap (σ τ : A →ₐ[K] A) :
    M →ₗ[K] SigmaTauDerivation K A M σ τ where
  toFun m₀ := innerDerivation σ τ m₀
  map_add' m₁ m₂ := ext fun f ↦ by
    simp only [innerDerivation_apply, smul_add, add_apply]
    abel
  map_smul' r m₀ := ext fun f ↦ by
    simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, innerDerivation_apply,
      smul_sub, smul_comm_ground_left]

/-- Evaluating `innerDerivationLinearMap` produces `innerDerivation`. -/
@[simp]
theorem innerDerivationLinearMap_apply (σ τ : A →ₐ[K] A) (m₀ : M) :
    innerDerivationLinearMap σ τ m₀ = innerDerivation σ τ m₀ := by rfl

/-- The $K$-submodule of inner $(\sigma,\tau)$-derivations. -/
def innerSubmodule (σ τ : A →ₐ[K] A) :
    Submodule K (SigmaTauDerivation K A M σ τ) :=
  LinearMap.range (innerDerivationLinearMap σ τ)

/-- A derivation lies in `innerSubmodule σ τ` iff it is inner. -/
@[simp]
theorem mem_innerSubmodule_iff {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A M σ τ) :
    X ∈ innerSubmodule σ τ ↔ X.IsInner := by
  simp [innerSubmodule, isInner_def, eq_comm]

end Inner

section InnerSelf
variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- Evaluating a self-valued `innerDerivation` gives `a₀ * τ f - σ f * a₀`. -/
theorem innerDerivation_self_apply (σ τ : A →ₐ[K] A) (a₀ f : A) :
    innerDerivation σ τ a₀ f = a₀ * τ f - σ f * a₀ := by rfl

end InnerSelf

/-! ### Symmetric $(\sigma,\tau)$-derivations (Definition 2.4 & Prop. 2.5) -/

section Symmetric
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommMonoid M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

/-- A $(\sigma,\tau)$-derivation `X` is *symmetric* if it is also a $(\tau,\sigma)$-derivation:
`X (f * g) = τ f • X g + op (σ g) • X f` for all `f, g : A` (Definition 2.4). -/
def IsSymmetric (X : SigmaTauDerivation K A M σ τ) : Prop :=
  ∀ f g : A, X (f * g) = τ f • X g + op (σ g) • X f

/-- Definitional characterization of `IsSymmetric`. -/
theorem isSymmetric_def (X : SigmaTauDerivation K A M σ τ) :
    X.IsSymmetric ↔ ∀ f g : A, X (f * g) = τ f • X g + op (σ g) • X f := Iff.rfl

/-- View a symmetric $(\sigma,\tau)$-derivation as a $(\tau,\sigma)$-derivation. -/
def swap (X : SigmaTauDerivation K A M σ τ) (h : X.IsSymmetric) :
    SigmaTauDerivation K A M τ σ where
  toLinearMap := X.toLinearMap
  leibniz' := h

/-- Definitional formula for `swap`. -/
theorem swap_def (X : SigmaTauDerivation K A M σ τ) (h : X.IsSymmetric) :
    (swap X h).toLinearMap = X.toLinearMap := by rfl

/-- Evaluating `swap X h` agrees with `X`. -/
@[simp]
theorem swap_apply (X : SigmaTauDerivation K A M σ τ) (h : X.IsSymmetric) (f : A) :
    swap X h f = X f := by rfl

/-- Swapping a symmetric derivation yields a symmetric $(\tau,\sigma)$-derivation. -/
theorem isSymmetric_swap (X : SigmaTauDerivation K A M σ τ) (h : X.IsSymmetric) :
    (swap X h).IsSymmetric :=
  fun f g ↦ X.leibniz f g

/-- A $(\sigma,\tau)$-derivation is symmetric iff its underlying map defines a
$(\tau,\sigma)$-derivation. -/
theorem isSymmetric_iff_exists_swap (X : SigmaTauDerivation K A M σ τ) :
    X.IsSymmetric ↔ ∃ Y : SigmaTauDerivation K A M τ σ, ∀ f : A, Y f = X f :=
  ⟨fun h ↦ ⟨swap X h, fun _ ↦ rfl⟩,
   fun ⟨Y, hY⟩ f g ↦ by simpa only [hY] using Y.leibniz f g⟩

end Symmetric

section SymmetricRing
variable {K A M : Type*} [CommSemiring K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

/-- Lemma 2.7 (`lemma:Xd.dX`): for any symmetric $(\sigma,\tau)$-derivation `X`,
`op (τ g - σ g) • X f = (τ f - σ f) • X g` for all `f, g : A`. -/
theorem IsSymmetric.mul_delta_eq_delta_mul
    {X : SigmaTauDerivation K A M σ τ} (hX : X.IsSymmetric) (f g : A) :
    op (τ g - σ g) • X f = (τ f - σ f) • X g := by
  have h := (X.leibniz f g).symm.trans (hX f g)
  rw [op_sub, sub_smul, sub_smul]
  exact eq_sub_iff_add_eq.mpr (by
    calc op (τ g) • X f - op (σ g) • X f + σ f • X g
        = (σ f • X g + op (τ g) • X f) - op (σ g) • X f := by abel
      _ = (τ f • X g + op (σ g) • X f) - op (σ g) • X f := by rw [h]
      _ = τ f • X g := add_sub_cancel_right _ _)

end SymmetricRing

section SymmetricSelfRing
variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A] {σ τ : A →ₐ[K] A}

/-- Special case of Lemma 2.7 for self-valued derivations `A → A`. -/
theorem IsSymmetric.mul_delta_eq_delta_mul_self
    {X : SigmaTauDerivation K A A σ τ} (hX : X.IsSymmetric) (f g : A) :
    X f * (τ g - σ g) = (τ f - σ f) * X g := by
  simpa only [op_smul_eq_mul, smul_eq_mul] using hX.mul_delta_eq_delta_mul f g

end SymmetricSelfRing

end SigmaTauDerivation

section CommSelf
variable {K : Type*} [CommSemiring K]

/-- Every $(\sigma,\tau)$-derivation on a commutative algebra `A` into `A` is symmetric. -/
theorem isSymmetric_of_commSemiring {A : Type*} [CommSemiring A] [Algebra K A]
    {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A A σ τ) : X.IsSymmetric := by
  intro f g
  rw [mul_comm f g, SigmaTauDerivation.leibniz_self]
  simp only [smul_eq_mul, op_smul_eq_mul]
  ring

/-- Every $(\sigma,\tau)$-derivation on a commutative ring algebra `A` into `A` is symmetric. -/
theorem isSymmetric_of_commRing {A : Type*} [CommRing A] [Algebra K A]
    {σ τ : A →ₐ[K] A} (X : SigmaTauDerivation K A A σ τ) : X.IsSymmetric :=
  isSymmetric_of_commSemiring X

end CommSelf

section DeltaExample
variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- The canonical inner symmetric $(\sigma,\tau)$-derivation `f ↦ τ f - σ f` (eq. 2.2). -/
def deltaDerivation (σ τ : A →ₐ[K] A) : SigmaTauDerivation K A A σ τ where
  toLinearMap := τ.toLinearMap - σ.toLinearMap
  leibniz' f g := by
    simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul,
      op_smul_eq_mul, mul_sub, sub_mul]
    abel

/-- Evaluating `deltaDerivation σ τ` at `f` yields `τ f - σ f`. -/
@[simp]
theorem deltaDerivation_apply (σ τ : A →ₐ[K] A) (f : A) :
    deltaDerivation σ τ f = τ f - σ f := by rfl

/-- `deltaDerivation σ τ` equals `SigmaTauDerivation.innerDerivation σ τ 1`. -/
theorem deltaDerivation_eq_innerDerivation_one (σ τ : A →ₐ[K] A) :
    deltaDerivation σ τ = SigmaTauDerivation.innerDerivation σ τ (1 : A) := by
  ext f
  simp

/-- `deltaDerivation σ τ` is inner. -/
theorem isInner_deltaDerivation (σ τ : A →ₐ[K] A) :
    (deltaDerivation σ τ).IsInner :=
  ⟨1, deltaDerivation_eq_innerDerivation_one σ τ⟩

/-- `deltaDerivation σ τ` is symmetric. -/
theorem isSymmetric_deltaDerivation (σ τ : A →ₐ[K] A) :
    (deltaDerivation σ τ).IsSymmetric := by
  intro f g
  simp only [deltaDerivation_apply, map_mul, smul_eq_mul, op_smul_eq_mul, mul_sub, sub_mul]
  abel

end DeltaExample

section JacksonExample
variable {K : Type*} [CommRing K]

/-- The dilation endomorphism `f(X) ↦ f(q * X)` on `Polynomial K`. -/
noncomputable def dilationAlgHom (q : K) : Polynomial K →ₐ[K] Polynomial K :=
  Polynomial.aeval (Polynomial.C q * Polynomial.X)

/-- `dilationAlgHom q` sends `X` to `C q * X`. -/
@[simp]
theorem dilationAlgHom_X (q : K) :
    dilationAlgHom q Polynomial.X = Polynomial.C q * Polynomial.X := by
  simp [dilationAlgHom]

/-- `dilationAlgHom q` fixes constants `C c`. -/
@[simp]
theorem dilationAlgHom_C (q c : K) :
    dilationAlgHom q (Polynomial.C c) = Polynomial.C c := by
  simp [dilationAlgHom]

/-- `dilationAlgHom q` sends `X ^ n` to `C (q ^ n) * X ^ n`. -/
@[simp]
theorem dilationAlgHom_X_pow (q : K) (n : ℕ) :
    dilationAlgHom q (Polynomial.X ^ n) = Polynomial.C (q ^ n) * Polynomial.X ^ n := by
  rw [dilationAlgHom, map_pow, Polynomial.aeval_X, mul_pow, Polynomial.C_pow]

/-- Evaluation at `0` is invariant under `dilationAlgHom q`. -/
@[simp]
theorem dilationAlgHom_eval_zero (q : K) (f : Polynomial K) :
    (dilationAlgHom q f).eval 0 = f.eval 0 := by
  let e : Polynomial K →+* K := Polynomial.evalRingHom 0
  have he : e.comp (dilationAlgHom q).toRingHom = e := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp [e]
    · simp [e]
  exact RingHom.congr_fun he f

/-- Constant coefficient is invariant under `dilationAlgHom q`. -/
@[simp]
theorem dilationAlgHom_coeff_zero (q : K) (f : Polynomial K) :
    (dilationAlgHom q f).coeff 0 = f.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    dilationAlgHom_eval_zero]

private noncomputable def jacksonLinearMap (q : K) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f.sum fun n c ↦
    Polynomial.C c * ∑ j ∈ Finset.range n, Polynomial.C (q ^ j) * Polynomial.X ^ (n - 1)
  map_add' f g := by
    refine Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ ?_)
    rw [map_add, add_mul]
  map_smul' r f := by
    rw [Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp)]
    simp only [smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul]
    rw [Polynomial.sum, Polynomial.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.C_mul, mul_assoc]

private theorem jacksonLinearMap_monomial (q c : K) (n : ℕ) :
    jacksonLinearMap q (Polynomial.monomial n c) =
      Polynomial.C c * ∑ j ∈ Finset.range n, Polynomial.C (q ^ j) * Polynomial.X ^ (n - 1) := by
  dsimp only [jacksonLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Polynomial.sum_monomial_index]
  simp

private theorem jacksonLinearMap_C_mul_X_pow (q c : K) (n : ℕ) :
    jacksonLinearMap q (Polynomial.C c * Polynomial.X ^ n) =
      Polynomial.C c * ∑ j ∈ Finset.range n, Polynomial.C (q ^ j) * Polynomial.X ^ (n - 1) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, jacksonLinearMap_monomial]

private theorem jacksonLinearMap_X_pow (q : K) (n : ℕ) :
    jacksonLinearMap q (Polynomial.X ^ n) =
      ∑ j ∈ Finset.range n, Polynomial.C (q ^ j) * Polynomial.X ^ (n - 1) := by
  rw [← one_mul (Polynomial.X ^ n), ← Polynomial.C_1, jacksonLinearMap_C_mul_X_pow,
    Polynomial.C_1, one_mul]

private theorem jacksonLinearMap_leibniz_monomial (q c d : K) (m n : ℕ) :
    jacksonLinearMap q (Polynomial.monomial m c * Polynomial.monomial n d) =
      dilationAlgHom q (Polynomial.monomial m c) *
          jacksonLinearMap q (Polynomial.monomial n d) +
        jacksonLinearMap q (Polynomial.monomial m c) * Polynomial.monomial n d := by
  rw [Polynomial.monomial_mul_monomial, jacksonLinearMap_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial (a := c),
    ← Polynomial.C_mul_X_pow_eq_monomial (a := d),
    _root_.map_mul (dilationAlgHom q), dilationAlgHom_C, dilationAlgHom_X_pow,
    jacksonLinearMap_C_mul_X_pow, jacksonLinearMap_C_mul_X_pow, Polynomial.C_mul]
  cases m with
  | zero =>
    simp [mul_assoc]
  | succ m =>
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero, mul_one,
        zero_add, Nat.add_sub_cancel]
      ring
    | succ n =>
      have hexp : m.succ + n.succ - 1 = m + n + 1 := by omega
      have hm1 : m.succ - 1 = m := by omega
      have hn1 : n.succ - 1 = n := by omega
      have hr : m.succ + n.succ = (m + 1) + (n + 1) := by omega
      rw [hexp, hm1, hn1, hr, Finset.sum_range_add]
      simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow : (Polynomial.X : Polynomial K) ^ (m + n + 1) =
            Polynomial.X ^ (m + 1) * Polynomial.X ^ n := by
          rw [← pow_add]; ring_nf
        rw [hpow, pow_add, Polynomial.C_mul]
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpow : (Polynomial.X : Polynomial K) ^ (m + n + 1) =
            Polynomial.X ^ m * Polynomial.X ^ (n + 1) := by
          rw [← pow_add]; ring_nf
        rw [hpow]
        ring

/-- The Jackson $q$-derivative $D_q$ on `Polynomial K`, defined as a polynomial-valued
$(\sigma,\mathrm{id})$-derivation for $\sigma(f)(X) = f(qX)$ (eq. 2.3). -/
noncomputable def jacksonDerivation (q : K) :
    SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (dilationAlgHom q) (AlgHom.id K (Polynomial K)) where
  toLinearMap := jacksonLinearMap q
  leibniz' f g := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      simp only [add_mul, map_add, hf₁, hf₂, smul_eq_mul, op_smul_eq_mul]
      ring
    | monomial m c =>
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ hg₁ hg₂ =>
        simp only [mul_add, map_add, hg₁, hg₂, smul_eq_mul, op_smul_eq_mul]
        ring
      | monomial n d =>
        simpa only [smul_eq_mul, op_smul_eq_mul, AlgHom.coe_id, id_eq] using
          jacksonLinearMap_leibniz_monomial q c d m n

/-- `jacksonDerivation q` evaluates on `X ^ n` as `∑ j ∈ range n, C (q ^ j) * X ^ (n - 1)`. -/
@[simp]
theorem jacksonDerivation_X_pow (q : K) (n : ℕ) :
    jacksonDerivation q (Polynomial.X ^ n) =
      ∑ j ∈ Finset.range n, Polynomial.C (q ^ j) * Polynomial.X ^ (n - 1) :=
  jacksonLinearMap_X_pow q n

/-- `jacksonDerivation q` sends `X` to `1`. -/
@[simp]
theorem jacksonDerivation_X (q : K) : jacksonDerivation q Polynomial.X = 1 := by
  simpa using jacksonDerivation_X_pow q 1

/-- `jacksonDerivation q` vanishes on constants `C c`. -/
@[simp]
theorem jacksonDerivation_C (q c : K) : jacksonDerivation q (Polynomial.C c) = 0 := by
  rw [← Polynomial.monomial_zero_left]
  change jacksonLinearMap q (Polynomial.monomial 0 c) = 0
  rw [jacksonLinearMap_monomial]
  simp

/-- Polynomial form of eq. (2.3): `((q - 1) * X) * D_q(f) = f(qX) - f(X)`. -/
theorem mul_jacksonDerivation (q : K) (f : Polynomial K) :
    (Polynomial.C (q - 1) * Polynomial.X) * jacksonDerivation q f =
      dilationAlgHom q f - f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, mul_add, hf₁, hf₂]
    ring
  | monomial n c =>
    change (Polynomial.C (q - 1) * Polynomial.X) * jacksonLinearMap q (Polynomial.monomial n c) =
      dilationAlgHom q (Polynomial.monomial n c) - Polynomial.monomial n c
    rw [jacksonLinearMap_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
      dilationAlgHom_C, dilationAlgHom_X_pow]
    cases n with
    | zero =>
      simp
    | succ n =>
      have hgeom : (q - 1) * ∑ j ∈ Finset.range (n + 1), q ^ j = q ^ (n + 1) - 1 :=
        mul_geom_sum q (n + 1)
      calc
        (Polynomial.C (q - 1) * Polynomial.X) *
            (Polynomial.C c * ∑ j ∈ Finset.range (n + 1),
              Polynomial.C (q ^ j) * Polynomial.X ^ n)
          = Polynomial.C c *
              (Polynomial.C (q - 1) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (q ^ j)) *
              (Polynomial.X * Polynomial.X ^ n) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = Polynomial.C c * Polynomial.C (q ^ (n + 1) - 1) * Polynomial.X ^ (n + 1) := by
            rw [← map_sum Polynomial.C, ← Polynomial.C_mul, hgeom, ← pow_succ']
        _ = Polynomial.C c * (Polynomial.C (q ^ (n + 1)) * Polynomial.X ^ (n + 1)) -
              Polynomial.C c * Polynomial.X ^ (n + 1) := by
            rw [Polynomial.C_sub, Polynomial.C_1]
            ring

/-- The Jackson derivative `jacksonDerivation q` is symmetric. -/
theorem isSymmetric_jacksonDerivation (q : K) : (jacksonDerivation q).IsSymmetric :=
  isSymmetric_of_commSemiring (jacksonDerivation q)

/-- The Jackson derivative `jacksonDerivation q` is not inner over any nontrivial `CommRing`. -/
theorem not_isInner_jacksonDerivation [Nontrivial K] (q : K) :
    ¬ (jacksonDerivation q).IsInner := by
  rintro ⟨m₀, hm₀⟩
  have hX := congrArg (fun D ↦ (D Polynomial.X).coeff 0) hm₀
  simp only [jacksonDerivation_X, AddMonoidAlgebra.coeff_one_zero,
    SigmaTauDerivation.innerDerivation_apply, AlgHom.coe_id, id_eq, dilationAlgHom_X,
    op_smul_eq_mul, smul_eq_mul, Polynomial.coeff_sub] at hX
  have h1 : (m₀ * Polynomial.X).coeff 0 = 0 := by simp
  have h2 : (Polynomial.C q * Polynomial.X * m₀).coeff 0 = 0 := by
    rw [mul_assoc, mul_comm Polynomial.X m₀, ← mul_assoc]
    simp
  rw [h1, h2, sub_zero] at hX
  exact one_ne_zero hX

end JacksonExample

section Prop25
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

/-- Proposition 2.5: If `m₀ : M` commutes with all `τ f` and `σ f`, then
`innerDerivation σ τ m₀` is symmetric. -/
theorem isSymmetric_innerDerivation_of_comm {m₀ : M}
    (hτ : ∀ f : A, op (τ f) • m₀ = τ f • m₀)
    (hσ : ∀ f : A, op (σ f) • m₀ = σ f • m₀) :
    (SigmaTauDerivation.innerDerivation σ τ m₀).IsSymmetric := by
  intro f g
  simp only [SigmaTauDerivation.innerDerivation_apply]
  rw [hτ (f * g), ← hσ (f * g), hτ g, ← hσ g, hτ f, ← hσ f]
  simp only [map_mul, mul_smul, op_mul, smul_sub]
  rw [smul_comm (τ f) (op (σ g)) m₀]
  abel

end Prop25

/-! ### Regular and strongly regular pairs (Definition 2.6) -/

section Regularity
variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- The difference map `δ(f) = τ(f) - σ(f)` associated to `(σ, τ)` (eq. 2.6). -/
def deltaMap (σ τ : A →ₐ[K] A) : A →ₗ[K] A :=
  τ.toLinearMap - σ.toLinearMap

/-- Evaluating `deltaMap σ τ` at `f` yields `τ f - σ f`. -/
@[simp]
theorem deltaMap_apply (σ τ : A →ₐ[K] A) (f : A) :
    deltaMap σ τ f = τ f - σ f := by rfl

/-- A pair `(σ, τ)` is *regular* if `τ f - σ f` is a regular element (not a zero divisor) for
some `f : A` (Definition 2.6). -/
def IsRegularPair (σ τ : A →ₐ[K] A) : Prop :=
  ∃ f : A, IsRegular (τ f - σ f)

/-- Definitional characterization of `IsRegularPair`. -/
theorem isRegularPair_def (σ τ : A →ₐ[K] A) :
    IsRegularPair σ τ ↔ ∃ f : A, IsRegular (τ f - σ f) := Iff.rfl

/-- Characterization of `IsRegularPair`. -/
@[simp]
theorem isRegularPair_iff (σ τ : A →ₐ[K] A) :
    IsRegularPair σ τ ↔ ∃ f : A, IsRegular (τ f - σ f) := Iff.rfl

/-- A pair `(σ, τ)` is *strongly regular* if `τ f - σ f` is a unit for some `f : A`
(Definition 2.6). -/
def IsStronglyRegularPair (σ τ : A →ₐ[K] A) : Prop :=
  ∃ f : A, IsUnit (τ f - σ f)

/-- Definitional characterization of `IsStronglyRegularPair`. -/
theorem isStronglyRegularPair_def (σ τ : A →ₐ[K] A) :
    IsStronglyRegularPair σ τ ↔ ∃ f : A, IsUnit (τ f - σ f) := Iff.rfl

/-- Characterization of `IsStronglyRegularPair`. -/
@[simp]
theorem isStronglyRegularPair_iff (σ τ : A →ₐ[K] A) :
    IsStronglyRegularPair σ τ ↔ ∃ f : A, IsUnit (τ f - σ f) := Iff.rfl

/-- Every strongly regular pair is regular. -/
theorem IsStronglyRegularPair.isRegularPair {σ τ : A →ₐ[K] A}
    (h : IsStronglyRegularPair σ τ) : IsRegularPair σ τ :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.isRegular⟩

/-- Regularity is symmetric in `(σ, τ)`. -/
theorem IsRegularPair.symm {σ τ : A →ₐ[K] A} (h : IsRegularPair σ τ) :
    IsRegularPair τ σ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  rw [← neg_sub (τ f) (σ f)]
  exact ⟨fun _ _ hab ↦ hf.left (by simpa only [neg_mul, neg_inj] using hab),
    fun _ _ hab ↦ hf.right (by simpa only [mul_neg, neg_inj] using hab)⟩

/-- Strong regularity is symmetric in `(σ, τ)`. -/
theorem IsStronglyRegularPair.symm {σ τ : A →ₐ[K] A} (h : IsStronglyRegularPair σ τ) :
    IsStronglyRegularPair τ σ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  rw [← neg_sub (τ f) (σ f)]
  exact hf.neg

/-- Over a domain, any pair of distinct endomorphisms is regular. -/
theorem IsRegularPair.of_ne_of_isDomain [IsDomain A] {σ τ : A →ₐ[K] A} (h : σ ≠ τ) :
    IsRegularPair σ τ := by
  have hne : ∃ f : A, σ f ≠ τ f := by
    by_contra hcon
    push Not at hcon
    exact h (AlgHom.ext hcon)
  rcases hne with ⟨f, hf⟩
  have hsub : τ f - σ f ≠ 0 := sub_ne_zero.mpr hf.symm
  exact ⟨f, ⟨fun _ _ hmul ↦ mul_left_cancel₀ hsub hmul,
    fun _ _ hmul ↦ mul_right_cancel₀ hsub hmul⟩⟩

end Regularity

section PolynomialExamples
variable {K : Type*}

/-- On `Polynomial K` over a domain, `(dilationAlgHom q, id)` is regular whenever `q ≠ 1`. -/
theorem isRegularPair_dilation_id [CommRing K] [IsDomain K] {q : K} (hq : q ≠ 1) :
    IsRegularPair (dilationAlgHom q) (AlgHom.id K (Polynomial K)) := by
  refine IsRegularPair.of_ne_of_isDomain ?_
  intro heq
  have hX := congrArg (fun φ ↦ (φ Polynomial.X).coeff 1) heq
  simp only [dilationAlgHom_X, AlgHom.coe_id, id_eq, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, mul_one] at hX
  exact hq hX

/-- On `Polynomial K` over a nontrivial `CommRing`, `(dilationAlgHom q, id)` is never
strongly regular. -/
theorem not_isStronglyRegularPair_dilation_id [CommRing K] [Nontrivial K] (q : K) :
    ¬ IsStronglyRegularPair (dilationAlgHom q) (AlgHom.id K (Polynomial K)) := by
  rintro ⟨p, u, hu⟩
  have h0 : ((AlgHom.id K (Polynomial K)) p - dilationAlgHom q p).coeff 0 = 0 := by
    simp
  have hmul := congrArg (fun r : Polynomial K ↦ r.coeff 0) u.mul_inv
  rw [hu] at hmul
  rw [Polynomial.mul_coeff_zero, h0, zero_mul, AddMonoidAlgebra.coeff_one_zero] at hmul
  exact zero_ne_one hmul

/-- The shift endomorphism `f(X) ↦ f(X - C h)` on `Polynomial K`. -/
noncomputable def shiftAlgHom [CommRing K] (h : K) : Polynomial K →ₐ[K] Polynomial K :=
  Polynomial.aeval (Polynomial.X - Polynomial.C h)

/-- `shiftAlgHom h` sends `X` to `X - C h`. -/
@[simp]
theorem shiftAlgHom_X [CommRing K] (h : K) :
    shiftAlgHom h Polynomial.X = Polynomial.X - Polynomial.C h := by
  simp [shiftAlgHom]

/-- `shiftAlgHom h` fixes constants `C c`. -/
@[simp]
theorem shiftAlgHom_C [CommRing K] (h c : K) :
    shiftAlgHom h (Polynomial.C c) = Polynomial.C c := by
  simp [shiftAlgHom]

/-- When `h` is a unit, `(shiftAlgHom h, id)` is strongly regular on `Polynomial K`. -/
theorem isStronglyRegularPair_shift_id_of_isUnit [CommRing K] {h : K} (hh : IsUnit h) :
    IsStronglyRegularPair (shiftAlgHom h) (AlgHom.id K (Polynomial K)) := by
  refine ⟨Polynomial.X, ?_⟩
  simp only [AlgHom.coe_id, id_eq, shiftAlgHom_X, sub_sub_cancel]
  exact hh.map Polynomial.C

/-- Over a field, `(shiftAlgHom h, id)` is strongly regular on `Polynomial K` for `h ≠ 0`. -/
theorem isStronglyRegularPair_shift_id [Field K] {h : K} (hh : h ≠ 0) :
    IsStronglyRegularPair (shiftAlgHom h) (AlgHom.id K (Polynomial K)) :=
  isStronglyRegularPair_shift_id_of_isUnit (IsUnit.mk0 h hh)

end PolynomialExamples

/-! ### Main innerness theorems (Lemma 2.7, Proposition 2.8, Corollary 2.9) -/

section StronglyRegularInner
variable {K A M : Type*} [CommSemiring K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  {σ τ : A →ₐ[K] A}

/-- Proposition 2.8 (`str reg symm der`): if `(σ, τ)` is strongly regular and `X` is a symmetric
$(\sigma,\tau)$-derivation with values in `M`, then there is a unique `m₀ : M` such that
`X f = op (τ f) • m₀ - σ f • m₀` and `m₀` commutes with `τ f` and `σ f` for all `f : A`. -/
theorem existsUnique_inner_comm_of_stronglyRegular [SMulCommClass A Aᵐᵒᵖ M]
    (hreg : IsStronglyRegularPair σ τ) {X : SigmaTauDerivation K A M σ τ}
    (hX : X.IsSymmetric) :
    ∃! m₀ : M, (∀ f : A, X f = op (τ f) • m₀ - σ f • m₀) ∧
      (∀ f : A, op (τ f) • m₀ = τ f • m₀ ∧ op (σ f) • m₀ = σ f • m₀) := by
  rcases hreg with ⟨g₀, u, hu⟩
  let m₀ : M := op (↑u⁻¹ : A) • X g₀
  have hX_eq : ∀ f : A, X f = (τ f - σ f) • m₀ := by
    intro f
    have hlemma := hX.mul_delta_eq_delta_mul f g₀
    rw [← hu] at hlemma
    have hact := congrArg (fun m : M ↦ op (↑u⁻¹ : A) • m) hlemma
    have hlhs : op (↑u⁻¹ : A) • (op (u : A) • X f) = X f := by
      rw [← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]
    have hrhs : op (↑u⁻¹ : A) • ((τ f - σ f) • X g₀) = (τ f - σ f) • m₀ := by
      rw [← smul_comm]
    exact hlhs.symm.trans (hact.trans hrhs)
  have hτ_comm : ∀ g : A, op (τ g) • m₀ = τ g • m₀ := by
    intro g
    have hleib := X.leibniz g₀ g
    rw [hX_eq (g₀ * g), hX_eq g, hX_eq g₀] at hleib
    have hop : op (τ g) • ((τ g₀ - σ g₀) • m₀) =
        τ g₀ • (op (τ g) • m₀) - σ g₀ • (op (τ g) • m₀) := by
      rw [← smul_comm, sub_smul]
    rw [hop] at hleib
    simp only [map_mul, sub_smul, mul_smul, smul_sub] at hleib
    have hdiff : (u : A) • (τ g • m₀ - op (τ g) • m₀) = 0 := by
      rw [hu, sub_smul, smul_sub, smul_sub]
      have h0 := sub_eq_zero.mpr hleib
      abel_nf at h0 ⊢
      exact h0
    have hcancel := congrArg (fun m : M ↦ (↑u⁻¹ : A) • m) hdiff
    rw [← mul_smul, Units.inv_mul, one_smul, smul_zero] at hcancel
    exact (sub_eq_zero.mp hcancel).symm
  have hσ_comm : ∀ g : A, op (σ g) • m₀ = σ g • m₀ := by
    intro g
    have hsym := hX g₀ g
    rw [hX_eq (g₀ * g), hX_eq g, hX_eq g₀] at hsym
    have hop : op (σ g) • ((τ g₀ - σ g₀) • m₀) =
        τ g₀ • (op (σ g) • m₀) - σ g₀ • (op (σ g) • m₀) := by
      rw [← smul_comm, sub_smul]
    rw [hop] at hsym
    simp only [map_mul, sub_smul, mul_smul, smul_sub] at hsym
    have hdiff : (u : A) • (op (σ g) • m₀ - σ g • m₀) = 0 := by
      rw [hu, sub_smul, smul_sub, smul_sub]
      have h0 := sub_eq_zero.mpr hsym
      abel_nf at h0 ⊢
      exact neg_eq_zero.mp (by abel_nf; simpa using h0)
    have hcancel := congrArg (fun m : M ↦ (↑u⁻¹ : A) • m) hdiff
    rw [← mul_smul, Units.inv_mul, one_smul, smul_zero] at hcancel
    exact sub_eq_zero.mp hcancel
  refine ⟨m₀, ⟨fun f ↦ ?_, fun f ↦ ⟨hτ_comm f, hσ_comm f⟩⟩, ?_⟩
  · rw [hX_eq f, sub_smul, hτ_comm f]
  · rintro n₀ ⟨hnX, hncomm⟩
    have h0 : (u : A) • n₀ = (u : A) • m₀ := by
      rw [hu, sub_smul, sub_smul, ← (hncomm g₀).1, ← hτ_comm g₀, ← hnX g₀, hX_eq g₀, sub_smul,
        hτ_comm g₀]
    have h1 := congrArg (fun m : M ↦ (↑u⁻¹ : A) • m) h0
    simpa only [← mul_smul, Units.inv_mul, one_smul] using h1

/-- Corollary 2.9 (`cor:strongly.regular.inner`): for a strongly regular pair `(σ, τ)`, every
symmetric $(\sigma,\tau)$-derivation with values in `M` is inner. -/
theorem isInner_of_stronglyRegular [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] (hreg : IsStronglyRegularPair σ τ)
    {X : SigmaTauDerivation K A M σ τ} (hX : X.IsSymmetric) : X.IsInner := by
  obtain ⟨m₀, ⟨hmX, _⟩, _⟩ := existsUnique_inner_comm_of_stronglyRegular hreg hX
  exact ⟨m₀, SigmaTauDerivation.ext hmX⟩

end StronglyRegularInner

end Papers.arxiv_2304_08918
