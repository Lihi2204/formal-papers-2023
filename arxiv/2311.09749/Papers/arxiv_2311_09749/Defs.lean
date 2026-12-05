module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Hosseini, Wu Jing, "Commuting Jordan
   derivations on triangular rings are zero", arXiv:2311.09749,
   https://arxiv.org/abs/2311.09749. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_09749/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.Defs
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import Mathlib.Tactic.Abel

/-!
# Definitions for Commuting Jordan Derivations on Triangular Rings

This module formalizes the foundational definitions for studying commuting Jordan derivations on
(possibly non-unital) triangular rings: 2-torsion-freeness for additive monoids and groups,
Condition (P) for associative rings, non-unital left modules and faithful/non-degenerate
bimodule actions, derivations, Jordan derivations, left/right Jordan derivations, centralizing
and commuting mappings, and the formal upper-triangular ring `TriangularRing A M B` together with
its Peirce corner embeddings.

## Main declarations

* `IsTwoTorsionFree`: additive monoids in which `2 • x = 0` implies `x = 0`.
* `IsConditionPRing`: associative rings satisfying Condition (P) (`∀ x, x * a * x = 0 → a = 0`).
* `NonUnitalModule`: left actions of a non-unital semiring distributing over both arguments.
* `IsLeftFaithfulAction`, `IsRightFaithfulAction`, `IsLeftNonDegenerateAction`,
  `IsRightNonDegenerateAction`: faithfulness and non-degeneracy conditions on bimodule actions.
* `IsDerivation`, `IsJordanDerivation`, `IsLeftJordanDerivation`, `IsRightJordanDerivation`:
  additive derivation and Jordan derivation predicates.
* `IsCentralizingOn`, `IsCommutingOn`, `IsCommutingMap`: centralizing and commuting predicates.
* `TriangularRing`: formal `2 × 2` upper-triangular ring `Tri(A, M, B)` over associative rings
  `A`, `B` and an `(A, B)`-bimodule `M`, with Peirce embeddings `diagTopLeft`, `offDiag`, and
  `diagBotRight`.

## Source correspondence

* `main.tex` (Section 1, lines 70–128): standing definitions of
  commutator `[x, y] = xy - yx`, 2-torsion-free rings and modules, prime/semiprime rings,
  Condition (P), derivations, Jordan derivations, left and right Jordan derivations, centralizing
  and commuting mappings, triangular rings `Tri(A, M, B)`, Peirce subspaces
  `T_{11}, T_{12}, T_{22}`, and faithful bimodules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09749

open MulOpposite

universe u v w

/-! ### 1. 2-Torsion-Free Additive Monoids and Condition (P) Rings -/

section TorsionAndConditionP

/-- An additive monoid `M` is *2-torsion-free* if `(2 : ℕ) • x = 0` implies `x = 0` for all
`x : M`. -/
class IsTwoTorsionFree (M : Type u) [AddCommMonoid M] : Prop where
  /-- Doubling an element yields zero only when the element itself is zero. -/
  two_nsmul_eq_zero : ∀ x : M, (2 : ℕ) • x = 0 → x = 0

/-- Any `ℕ`-torsion-free additive monoid (`NoZeroSMulDivisors ℕ M`) is 2-torsion-free. -/
instance (priority := 100) NoZeroSMulDivisors.toIsTwoTorsionFree (M : Type u) [AddCommMonoid M]
    [NoZeroSMulDivisors ℕ M] : IsTwoTorsionFree M where
  two_nsmul_eq_zero _ hx := (eq_zero_or_eq_zero_of_smul_eq_zero hx).resolve_left (by decide)

/-- In a 2-torsion-free additive group `G`, equality after doubling (`(2 : ℕ) • x = (2 : ℕ) • y`)
implies `x = y`. -/
theorem IsTwoTorsionFree.eq_of_two_nsmul_eq {G : Type u} [AddCommGroup G] [IsTwoTorsionFree G]
    {x y : G} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  have hsub : (2 : ℕ) • (x - y) = 0 := by
    rw [nsmul_sub, h, sub_self]
  exact sub_eq_zero.mp (IsTwoTorsionFree.two_nsmul_eq_zero (x - y) hsub)

/-- Every `AddSubgroup` of a 2-torsion-free additive group is 2-torsion-free. -/
instance AddSubgroup.instIsTwoTorsionFree {G : Type u} [AddCommGroup G] [IsTwoTorsionFree G]
    (H : AddSubgroup G) : IsTwoTorsionFree H where
  two_nsmul_eq_zero x hx := by
    apply Subtype.ext
    have hx' : (2 : ℕ) • (x : G) = 0 := congrArg Subtype.val hx
    exact IsTwoTorsionFree.two_nsmul_eq_zero (x : G) hx'

/-- Every `NonUnitalSubring` of a 2-torsion-free non-unital ring is 2-torsion-free. -/
instance NonUnitalSubring.instIsTwoTorsionFree {R : Type u} [NonUnitalRing R] [IsTwoTorsionFree R]
    (S : NonUnitalSubring R) : IsTwoTorsionFree S where
  two_nsmul_eq_zero x hx := by
    apply Subtype.ext
    have hx' : (2 : ℕ) • (x : R) = 0 := congrArg Subtype.val hx
    exact IsTwoTorsionFree.two_nsmul_eq_zero (x : R) hx'

/-- An additive monoid `M` is *n-torsion-free* (`n > 1`) if `n • x = 0` implies `x = 0` for all
`x : M`. -/
class IsNTorsionFree (n : ℕ) (M : Type u) [AddCommMonoid M] : Prop where
  /-- Scalar multiplication by `n` vanishes only at `0`. -/
  nsmul_eq_zero : ∀ x : M, n • x = 0 → x = 0

/-- Every 2-torsion-free additive monoid is `2`-torsion-free in the sense of `IsNTorsionFree 2`. -/
instance (priority := 100) IsTwoTorsionFree.toIsNTorsionFree (M : Type u) [AddCommMonoid M]
    [IsTwoTorsionFree M] : IsNTorsionFree 2 M where
  nsmul_eq_zero := IsTwoTorsionFree.two_nsmul_eq_zero

/-- An associative (possibly non-unital) ring `R` satisfies *Condition (P)* if `x * a * x = 0` for
all `x : R` implies `a = 0`. -/
class IsConditionPRing (R : Type u) [NonUnitalRing R] : Prop where
  /-- Condition (P): if `x * a * x = 0` for every `x : R`, then `a = 0`. -/
  eq_zero_of_mul_self_sandwich : ∀ a : R, (∀ x : R, x * a * x = 0) → a = 0

/-- Every unital associative ring satisfies Condition (P), witnessed at `x = 1`. -/
instance (priority := 100) Ring.toIsConditionPRing (R : Type u) [Ring R] :
    IsConditionPRing R where
  eq_zero_of_mul_self_sandwich a ha := by
    have h1 := ha 1
    simpa only [one_mul, mul_one] using h1

end TorsionAndConditionP

/-! ### 2. Non-Unital Modules and Bimodule Faithfulness -/

section NonUnitalBimodule

/-- A left module action of a (possibly non-unital) semiring `R` on an additive commutative monoid
`M`, requiring distributivity in both variables and associativity `(r * s) • m = r • (s • m)`
without assuming a multiplicative identity in `R`. -/
class NonUnitalModule (R : Type u) (M : Type v) [NonUnitalSemiring R] [AddCommMonoid M]
    extends DistribSMul R M where
  /-- Scalar multiplication is associative with ring multiplication. -/
  mul_smul : ∀ (r s : R) (m : M), (r * s) • m = r • (s • m)
  /-- Scalar multiplication distributes over addition in the ring argument. -/
  add_smul : ∀ (r s : R) (m : M), (r + s) • m = r • m + s • m

/-- Every `NonUnitalModule R M` satisfies `IsScalarTower R R M`. -/
instance (priority := 100) NonUnitalModule.toIsScalarTower (R : Type u) (M : Type v)
    [NonUnitalSemiring R] [AddCommMonoid M] [NonUnitalModule R M] : IsScalarTower R R M where
  smul_assoc := NonUnitalModule.mul_smul

/-- Every unital `Module R M` over a semiring `R` is a `NonUnitalModule R M`. -/
instance (priority := 100) Module.toNonUnitalModule (R : Type u) (M : Type v) [Semiring R]
    [AddCommMonoid M] [Module R M] : NonUnitalModule R M where
  mul_smul r s m := mul_smul r s m
  add_smul := Module.add_smul

/-- Every non-unital semiring `R` is a left `NonUnitalModule` over itself via multiplication. -/
instance (priority := 100) NonUnitalSemiring.toNonUnitalModule (R : Type u)
    [NonUnitalSemiring R] : NonUnitalModule R R where
  mul_smul := mul_assoc
  add_smul := right_distrib

/-- Every non-unital semiring `R` is a left `NonUnitalModule` over `Rᵐᵒᵖ` via right
multiplication. -/
instance (priority := 100) NonUnitalSemiring.toNonUnitalModuleOpposite (R : Type u)
    [NonUnitalSemiring R] : NonUnitalModule Rᵐᵒᵖ R where
  smul_add r m₁ m₂ := right_distrib m₁ m₂ r.unop
  smul_zero r := zero_mul r.unop
  mul_smul r s m := (mul_assoc m s.unop r.unop).symm
  add_smul r s m := left_distrib m r.unop s.unop

/-- In a `NonUnitalModule R M` over a non-unital ring `R`, scalar multiplication by `0 : R`
vanishes. -/
@[simp]
theorem NonUnitalModule.zero_smul {R : Type u} {M : Type v} [NonUnitalRing R] [AddCommGroup M]
    [NonUnitalModule R M] (m : M) : (0 : R) • m = 0 := by
  have h : (0 : R) • m = (0 : R) • m + (0 : R) • m := by
    calc
      (0 : R) • m = ((0 : R) + 0) • m := by rw [zero_add]
      _ = (0 : R) • m + (0 : R) • m := NonUnitalModule.add_smul 0 0 m
  exact left_eq_add.mp h

/-- A left action of `R` on `M` is *left faithful* if `a • m = 0` for all `m : M` implies
`a = 0`. -/
class IsLeftFaithfulAction (R : Type u) (M : Type v) [Zero R] [Zero M] [SMul R M] : Prop where
  /-- Only `0 : R` annihilates every element of `M` on the left. -/
  eq_zero_of_forall_smul_eq_zero : ∀ a : R, (∀ m : M, a • m = 0) → a = 0

/-- A right action of `S` on `M` (expressed via `Sᵐᵒᵖ`) is *right faithful* if `op b • m = 0` for
all `m : M` implies `b = 0`. -/
class IsRightFaithfulAction (S : Type u) (M : Type v) [Zero S] [Zero M] [SMul Sᵐᵒᵖ M] : Prop where
  /-- Only `0 : S` annihilates every element of `M` on the right. -/
  eq_zero_of_forall_op_smul_eq_zero : ∀ b : S, (∀ m : M, MulOpposite.op b • m = 0) → b = 0

/-- A left action of `R` on `M` is *left non-degenerate* if `a • m = 0` for all `a : R` implies
`m = 0`. -/
class IsLeftNonDegenerateAction (R : Type u) (M : Type v) [Zero R] [Zero M] [SMul R M] : Prop where
  /-- Only `0 : M` is annihilated on the left by all of `R`. -/
  eq_zero_of_forall_smul_eq_zero : ∀ m : M, (∀ a : R, a • m = 0) → m = 0

/-- A right action of `S` on `M` (expressed via `Sᵐᵒᵖ`) is *right non-degenerate* if
`op b • m = 0` for all `b : S` implies `m = 0`. -/
class IsRightNonDegenerateAction (S : Type u) (M : Type v) [Zero S] [Zero M] [SMul Sᵐᵒᵖ M] :
    Prop where
  /-- Only `0 : M` is annihilated on the right by all of `S`. -/
  eq_zero_of_forall_op_smul_eq_zero : ∀ m : M, (∀ b : S, MulOpposite.op b • m = 0) → m = 0

end NonUnitalBimodule

/-! ### 3. Derivations, Jordan Derivations, and Commuting Maps -/

section DerivationPredicates

variable {R : Type u} [NonUnitalRing R]

/-- An additive map `Δ : R →+ R` is a *derivation* if `Δ (a * b) = Δ a * b + a * Δ b` for all
`a, b : R`. -/
def IsDerivation (Δ : R →+ R) : Prop :=
  ∀ a b : R, Δ (a * b) = Δ a * b + a * Δ b

/-- Characterization of `IsDerivation`. -/
theorem isDerivation_iff (Δ : R →+ R) :
    IsDerivation Δ ↔ ∀ a b : R, Δ (a * b) = Δ a * b + a * Δ b := Iff.rfl

/-- An additive map `Δ : R →+ R` is a *Jordan derivation* if `Δ (a * a) = Δ a * a + a * Δ a`
for all `a : R`. -/
def IsJordanDerivation (Δ : R →+ R) : Prop :=
  ∀ a : R, Δ (a * a) = Δ a * a + a * Δ a

/-- Characterization of `IsJordanDerivation`. -/
theorem isJordanDerivation_iff (Δ : R →+ R) :
    IsJordanDerivation Δ ↔ ∀ a : R, Δ (a * a) = Δ a * a + a * Δ a := Iff.rfl

/-- Every derivation on `R` is a Jordan derivation. -/
theorem IsDerivation.isJordanDerivation {Δ : R →+ R} (hΔ : IsDerivation Δ) :
    IsJordanDerivation Δ :=
  fun a ↦ hΔ a a

/-- An additive map `Δ : R →+ R` is a *left Jordan derivation* if
`Δ (a * a) = (2 : ℕ) • (a * Δ a)` for all `a : R`. -/
def IsLeftJordanDerivation (Δ : R →+ R) : Prop :=
  ∀ a : R, Δ (a * a) = (2 : ℕ) • (a * Δ a)

/-- Characterization of `IsLeftJordanDerivation`. -/
theorem isLeftJordanDerivation_iff (Δ : R →+ R) :
    IsLeftJordanDerivation Δ ↔ ∀ a : R, Δ (a * a) = (2 : ℕ) • (a * Δ a) := Iff.rfl

/-- An additive map `Δ : R →+ R` is a *right Jordan derivation* if
`Δ (a * a) = (2 : ℕ) • (Δ a * a)` for all `a : R`. -/
def IsRightJordanDerivation (Δ : R →+ R) : Prop :=
  ∀ a : R, Δ (a * a) = (2 : ℕ) • (Δ a * a)

/-- Characterization of `IsRightJordanDerivation`. -/
theorem isRightJordanDerivation_iff (Δ : R →+ R) :
    IsRightJordanDerivation Δ ↔ ∀ a : R, Δ (a * a) = (2 : ℕ) • (Δ a * a) := Iff.rfl

/-- A mapping `F : R → R` is *centralizing* on a subset `X : Set R` if `⁅F x, x⁆` lies in the
center `NonUnitalSubring.center R` for all `x ∈ X`. -/
def IsCentralizingOn (X : Set R) (F : R → R) : Prop :=
  ∀ x ∈ X, ⁅F x, x⁆ ∈ NonUnitalSubring.center R

/-- Characterization of `IsCentralizingOn`. -/
theorem isCentralizingOn_iff (X : Set R) (F : R → R) :
    IsCentralizingOn X F ↔ ∀ x ∈ X, ⁅F x, x⁆ ∈ NonUnitalSubring.center R := Iff.rfl

/-- A mapping `F : R → R` is *commuting* on a subset `X : Set R` if `⁅F x, x⁆ = 0` for all
`x ∈ X`. -/
def IsCommutingOn (X : Set R) (F : R → R) : Prop :=
  ∀ x ∈ X, ⁅F x, x⁆ = 0

/-- Characterization of `IsCommutingOn`. -/
theorem isCommutingOn_iff (X : Set R) (F : R → R) :
    IsCommutingOn X F ↔ ∀ x ∈ X, ⁅F x, x⁆ = 0 := Iff.rfl

/-- A mapping `F : R → R` is *commuting* (on all of `R`) if `⁅F x, x⁆ = 0` for all `x : R`. -/
def IsCommutingMap (F : R → R) : Prop :=
  ∀ x : R, ⁅F x, x⁆ = 0

/-- Characterization of `IsCommutingMap`. -/
theorem isCommutingMap_iff (F : R → R) :
    IsCommutingMap F ↔ ∀ x : R, ⁅F x, x⁆ = 0 := Iff.rfl

/-- Characterization of `IsCommutingMap` in terms of `F x * x = x * F x`. -/
@[simp]
theorem isCommutingMap_iff_mul_eq {F : R → R} :
    IsCommutingMap F ↔ ∀ x : R, F x * x = x * F x := by
  simp only [IsCommutingMap, Ring.lie_def, sub_eq_zero]

/-- Any commuting map on `R` is centralizing on every subset `X : Set R`. -/
theorem IsCommutingMap.isCentralizingOn {F : R → R} (hF : IsCommutingMap F) (X : Set R) :
    IsCentralizingOn X F := by
  intro x _
  rw [hF x]
  exact zero_mem _

end DerivationPredicates

/-! ### 4. Formal Upper-Triangular Rings `Tri(A, M, B)` -/

section TriangularRingDef

/-- The formal upper-triangular ring `Tri(A, M, B)` whose elements are upper-triangular `2 × 2`
block matrices `[[a, m], [0, b]]` with `a : A`, `m : M`, and `b : B`. -/
@[ext]
structure TriangularRing (A : Type u) (M : Type v) (B : Type w) where
  /-- The `(1, 1)` entry in `A`. -/
  topLeft : A
  /-- The `(1, 2)` entry in `M`. -/
  topRight : M
  /-- The `(2, 2)` entry in `B`. -/
  botRight : B

namespace TriangularRing

section AddGroupStructure

variable {A : Type u} {M : Type v} {B : Type w} [AddCommGroup A] [AddCommGroup M] [AddCommGroup B]

/-- Zero element of `TriangularRing A M B`. -/
instance instZero : Zero (TriangularRing A M B) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `TriangularRing A M B`. -/
instance instAdd : Add (TriangularRing A M B) :=
  ⟨fun x y ↦ ⟨x.topLeft + y.topLeft, x.topRight + y.topRight, x.botRight + y.botRight⟩⟩

/-- Componentwise negation on `TriangularRing A M B`. -/
instance instNeg : Neg (TriangularRing A M B) :=
  ⟨fun x ↦ ⟨-x.topLeft, -x.topRight, -x.botRight⟩⟩

/-- Componentwise subtraction on `TriangularRing A M B`. -/
instance instSub : Sub (TriangularRing A M B) :=
  ⟨fun x y ↦ ⟨x.topLeft - y.topLeft, x.topRight - y.topRight, x.botRight - y.botRight⟩⟩

/-- Natural scalar multiplication on `TriangularRing A M B`. -/
instance instNSmul : SMul ℕ (TriangularRing A M B) :=
  ⟨fun n x ↦ ⟨n • x.topLeft, n • x.topRight, n • x.botRight⟩⟩

/-- Integer scalar multiplication on `TriangularRing A M B`. -/
instance instZSmul : SMul ℤ (TriangularRing A M B) :=
  ⟨fun n x ↦ ⟨n • x.topLeft, n • x.topRight, n • x.botRight⟩⟩

@[simp] theorem zero_topLeft : (0 : TriangularRing A M B).topLeft = 0 := rfl
@[simp] theorem zero_topRight : (0 : TriangularRing A M B).topRight = 0 := rfl
@[simp] theorem zero_botRight : (0 : TriangularRing A M B).botRight = 0 := rfl

@[simp] theorem add_topLeft (x y : TriangularRing A M B) :
    (x + y).topLeft = x.topLeft + y.topLeft := rfl
@[simp] theorem add_topRight (x y : TriangularRing A M B) :
    (x + y).topRight = x.topRight + y.topRight := rfl
@[simp] theorem add_botRight (x y : TriangularRing A M B) :
    (x + y).botRight = x.botRight + y.botRight := rfl

@[simp] theorem neg_topLeft (x : TriangularRing A M B) : (-x).topLeft = -x.topLeft := rfl
@[simp] theorem neg_topRight (x : TriangularRing A M B) : (-x).topRight = -x.topRight := rfl
@[simp] theorem neg_botRight (x : TriangularRing A M B) : (-x).botRight = -x.botRight := rfl

@[simp] theorem sub_topLeft (x y : TriangularRing A M B) :
    (x - y).topLeft = x.topLeft - y.topLeft := rfl
@[simp] theorem sub_topRight (x y : TriangularRing A M B) :
    (x - y).topRight = x.topRight - y.topRight := rfl
@[simp] theorem sub_botRight (x y : TriangularRing A M B) :
    (x - y).botRight = x.botRight - y.botRight := rfl

@[simp] theorem nsmul_topLeft (n : ℕ) (x : TriangularRing A M B) :
    (n • x).topLeft = n • x.topLeft := rfl
@[simp] theorem nsmul_topRight (n : ℕ) (x : TriangularRing A M B) :
    (n • x).topRight = n • x.topRight := rfl
@[simp] theorem nsmul_botRight (n : ℕ) (x : TriangularRing A M B) :
    (n • x).botRight = n • x.botRight := rfl

@[simp] theorem zsmul_topLeft (n : ℤ) (x : TriangularRing A M B) :
    (n • x).topLeft = n • x.topLeft := rfl
@[simp] theorem zsmul_topRight (n : ℤ) (x : TriangularRing A M B) :
    (n • x).topRight = n • x.topRight := rfl
@[simp] theorem zsmul_botRight (n : ℤ) (x : TriangularRing A M B) :
    (n • x).botRight = n • x.botRight := rfl

/-- Additive commutative group structure on `TriangularRing A M B`. -/
instance instAddCommGroup : AddCommGroup (TriangularRing A M B) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by
    ext
    · exact SubNegMonoid.zsmul_succ' n x.topLeft
    · exact SubNegMonoid.zsmul_succ' n x.topRight
    · exact SubNegMonoid.zsmul_succ' n x.botRight
  zsmul_neg' n x := by
    ext
    · exact SubNegMonoid.zsmul_neg' n x.topLeft
    · exact SubNegMonoid.zsmul_neg' n x.topRight
    · exact SubNegMonoid.zsmul_neg' n x.botRight
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

/-- `TriangularRing A M B` is 2-torsion-free whenever `A`, `M`, and `B` are. -/
instance instIsTwoTorsionFree [IsTwoTorsionFree A] [IsTwoTorsionFree M] [IsTwoTorsionFree B] :
    IsTwoTorsionFree (TriangularRing A M B) where
  two_nsmul_eq_zero x hx := by
    ext
    · exact IsTwoTorsionFree.two_nsmul_eq_zero x.topLeft (congrArg topLeft hx)
    · exact IsTwoTorsionFree.two_nsmul_eq_zero x.topRight (congrArg topRight hx)
    · exact IsTwoTorsionFree.two_nsmul_eq_zero x.botRight (congrArg botRight hx)

end AddGroupStructure

section MulOperation

variable {A : Type u} {M : Type v} {B : Type w}
  [Mul A] [Mul B] [Add M] [SMul A M] [SMul Bᵐᵒᵖ M]

/-- Upper-triangular block multiplication on `TriangularRing A M B`:
`[[a₁, m₁], [0, b₁]] * [[a₂, m₂], [0, b₂]] = [[a₁ * a₂, a₁ • m₂ + op b₂ • m₁], [0, b₁ * b₂]]`. -/
instance instMul : Mul (TriangularRing A M B) :=
  ⟨fun x y ↦ ⟨x.topLeft * y.topLeft,
    x.topLeft • y.topRight + MulOpposite.op y.botRight • x.topRight,
    x.botRight * y.botRight⟩⟩

@[simp] theorem mul_topLeft (x y : TriangularRing A M B) :
    (x * y).topLeft = x.topLeft * y.topLeft := rfl
@[simp] theorem mul_topRight (x y : TriangularRing A M B) :
    (x * y).topRight = x.topLeft • y.topRight + MulOpposite.op y.botRight • x.topRight := rfl
@[simp] theorem mul_botRight (x y : TriangularRing A M B) :
    (x * y).botRight = x.botRight * y.botRight := rfl

end MulOperation

section NonUnitalRingStructure

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- Associative non-unital ring structure on `TriangularRing A M B`. -/
instance instNonUnitalRing : NonUnitalRing (TriangularRing A M B) where
  left_distrib x y z := by
    ext
    · exact left_distrib x.topLeft y.topLeft z.topLeft
    · simp only [mul_topRight, add_topRight, add_botRight, smul_add, op_add,
        NonUnitalModule.add_smul]
      abel
    · exact left_distrib x.botRight y.botRight z.botRight
  right_distrib x y z := by
    ext
    · exact right_distrib x.topLeft y.topLeft z.topLeft
    · simp only [mul_topRight, add_topLeft, add_topRight, NonUnitalModule.add_smul, smul_add]
      abel
    · exact right_distrib x.botRight y.botRight z.botRight
  zero_mul x := by
    ext
    · exact zero_mul x.topLeft
    · simp only [mul_topRight, zero_topLeft, zero_topRight, NonUnitalModule.zero_smul, smul_zero,
        add_zero]
    · exact zero_mul x.botRight
  mul_zero x := by
    ext
    · exact mul_zero x.topLeft
    · simp only [mul_topRight, zero_topRight, zero_botRight, smul_zero, op_zero,
        NonUnitalModule.zero_smul, add_zero]
    · exact mul_zero x.botRight
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.topLeft y.topLeft z.topLeft
    · simp only [mul_topRight, mul_topLeft, mul_botRight, smul_add, op_mul,
        NonUnitalModule.mul_smul, smul_comm]
      abel
    · exact mul_assoc x.botRight y.botRight z.botRight

end NonUnitalRingStructure

section UnitalOne

variable {A : Type u} {M : Type v} {B : Type w} [One A] [Zero M] [One B]

/-- Multiplicative identity `[[1, 0], [0, 1]]` when `A` and `B` have `1` and `M` has `0`. -/
instance instOne : One (TriangularRing A M B) := ⟨⟨1, 0, 1⟩⟩

@[simp] theorem one_topLeft : (1 : TriangularRing A M B).topLeft = 1 := rfl
@[simp] theorem one_topRight : (1 : TriangularRing A M B).topRight = 0 := rfl
@[simp] theorem one_botRight : (1 : TriangularRing A M B).botRight = 1 := rfl

end UnitalOne

section UnitalRingStructure

variable {A : Type u} {M : Type v} {B : Type w}
  [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- Unital ring structure on `TriangularRing A M B` when `A` and `B` are unital rings and `M` is
a unital `(A, B)`-bimodule. -/
instance instRing : Ring (TriangularRing A M B) where
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

end UnitalRingStructure

/-! ### 5. Peirce Corner Embeddings `T₁₁`, `T₁₂`, `T₂₂` -/

section PeirceCorners

variable {A : Type u} {M : Type v} {B : Type w} [AddCommGroup A] [AddCommGroup M] [AddCommGroup B]

/-- Additive embedding `a ↦ [[a, 0], [0, 0]]` into the `(1, 1)` Peirce corner `T₁₁`. -/
@[expose] def diagTopLeft : A →+ TriangularRing A M B where
  toFun a := ⟨a, 0, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Additive embedding `m ↦ [[0, m], [0, 0]]` into the `(1, 2)` Peirce corner `T₁₂`. -/
@[expose] def offDiag : M →+ TriangularRing A M B where
  toFun m := ⟨0, m, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Additive embedding `b ↦ [[0, 0], [0, b]]` into the `(2, 2)` Peirce corner `T₂₂`. -/
@[expose] def diagBotRight : B →+ TriangularRing A M B where
  toFun b := ⟨0, 0, b⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] theorem diagTopLeft_topLeft (a : A) :
    (diagTopLeft (M := M) (B := B) a).topLeft = a := rfl
@[simp] theorem diagTopLeft_topRight (a : A) :
    (diagTopLeft (M := M) (B := B) a).topRight = 0 := rfl
@[simp] theorem diagTopLeft_botRight (a : A) :
    (diagTopLeft (M := M) (B := B) a).botRight = 0 := rfl

@[simp] theorem offDiag_topLeft (m : M) :
    (offDiag (A := A) (B := B) m).topLeft = 0 := rfl
@[simp] theorem offDiag_topRight (m : M) :
    (offDiag (A := A) (B := B) m).topRight = m := rfl
@[simp] theorem offDiag_botRight (m : M) :
    (offDiag (A := A) (B := B) m).botRight = 0 := rfl

@[simp] theorem diagBotRight_topLeft (b : B) :
    (diagBotRight (A := A) (M := M) b).topLeft = 0 := rfl
@[simp] theorem diagBotRight_topRight (b : B) :
    (diagBotRight (A := A) (M := M) b).topRight = 0 := rfl
@[simp] theorem diagBotRight_botRight (b : B) :
    (diagBotRight (A := A) (M := M) b).botRight = b := rfl

/-- Every element `x` of `TriangularRing A M B` decomposes as
`diagTopLeft x.topLeft + offDiag x.topRight + diagBotRight x.botRight`. -/
theorem eq_diagTopLeft_add_offDiag_add_diagBotRight (x : TriangularRing A M B) :
    x = diagTopLeft x.topLeft + offDiag x.topRight + diagBotRight x.botRight := by
  ext <;> simp

end PeirceCorners

section PeirceMultiplication

variable {A : Type u} {M : Type v} {B : Type w}
  [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
  [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M]

@[simp]
theorem diagTopLeft_mul_diagTopLeft (a₁ a₂ : A) :
    diagTopLeft (M := M) (B := B) a₁ * diagTopLeft a₂ = diagTopLeft (a₁ * a₂) := by
  ext <;> simp

@[simp]
theorem diagTopLeft_mul_offDiag (a : A) (m : M) :
    diagTopLeft (M := M) (B := B) a * offDiag m = offDiag (a • m) := by
  ext <;> simp

@[simp]
theorem diagTopLeft_mul_diagBotRight (a : A) (b : B) :
    diagTopLeft (M := M) (B := B) a * diagBotRight b = 0 := by
  ext <;> simp

@[simp]
theorem offDiag_mul_diagTopLeft (m : M) (a : A) :
    offDiag (A := A) (B := B) m * diagTopLeft a = 0 := by
  ext <;> simp

@[simp]
theorem offDiag_mul_offDiag (m₁ m₂ : M) :
    offDiag (A := A) (B := B) m₁ * offDiag m₂ = 0 := by
  ext <;> simp

@[simp]
theorem offDiag_mul_diagBotRight (m : M) (b : B) :
    offDiag (A := A) (B := B) m * diagBotRight b = offDiag (MulOpposite.op b • m) := by
  ext <;> simp

@[simp]
theorem diagBotRight_mul_diagTopLeft (b : B) (a : A) :
    diagBotRight (A := A) (M := M) b * diagTopLeft a = 0 := by
  ext <;> simp

@[simp]
theorem diagBotRight_mul_offDiag (b : B) (m : M) :
    diagBotRight (A := A) (M := M) b * offDiag m = 0 := by
  ext <;> simp

@[simp]
theorem diagBotRight_mul_diagBotRight (b₁ b₂ : B) :
    diagBotRight (A := A) (M := M) b₁ * diagBotRight b₂ = diagBotRight (b₁ * b₂) := by
  ext <;> simp

end PeirceMultiplication

end TriangularRing

end TriangularRingDef

end Papers.arxiv_2311_09749
