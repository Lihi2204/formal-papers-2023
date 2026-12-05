module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kylie Bennett, Elizabeth Heil, Jacob
   Laubacher, "Secondary Hochschild cohomology and derivations", arXiv:2302.11620,
   https://arxiv.org/abs/2302.11620. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Kaehler.Universal
public import PaperLib.RingTheory.Kaehler.Secondary
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Universal and Secondary Derivations

This file formalizes the preliminary theory of universal derivations and the foundational
definitions, reductions, and polynomial example for secondary derivations from Kylie Bennett,
Elizabeth Heil, and Jacob Laubacher, *Secondary Hochschild cohomology and derivations*
(`arXiv:2302.11620`, `main.tex`).

## Main declarations

* `Papers.arxiv_2302_11620.IsUniversalDerivationIn`: universal property of an algebra derivation
  with target modules in an arbitrary universe.
* `Papers.arxiv_2302_11620.kaehlerD_isUniversalDerivation`: universality of
  `KaehlerDifferential.D k A`.
* `Papers.arxiv_2302_11620.isUniversalDerivationIn_iff_isKaehlerDifferential`: equivalence with
  `Derivation.IsKaehlerDifferential` when the algebra and codomain module share a universe.
* `Papers.arxiv_2302_11620.kaehlerHomEquivDerivation`: `A`-linear isomorphism between
  `Ω[A⁄k] →ₗ[A] M` and `Derivation k A M`.
* `Papers.arxiv_2302_11620.SecondaryDerivation`: secondary derivations of a commutative triple
  `(A, B, ε)` with values in an `A`-module `M`, equipped with `FunLike`, `AddCommGroup`,
  `Module k`, `Module A`, and `IsScalarTower k A` structures and Leibniz bridge
  `SecondaryDerivation.map_mul_tensor` via `RingTheory.tripleMulHom`.
* `Papers.arxiv_2302_11620.SecondaryDerivation.baseEquivDerivation`: canonical `A`-linear
  isomorphism `SecondaryDerivation k A k (Algebra.ofId k A) M ≃ₗ[A] Derivation k A M`.
* `Papers.arxiv_2302_11620.polyEvenSubalgebra`,
  `Papers.arxiv_2302_11620.polyEvenInclusion`,
  `Papers.arxiv_2302_11620.polySecondaryDerivation`: nontrivial polynomial secondary derivation
  for the triple `(k[X], k[X^2], ι)`.

## Source correspondence

Corresponds to `main.tex`:

* Section 2.4: Definition  (`IsUniversalDerivationIn`),
  Proposition  (`kaehlerD_isUniversalDerivation`), and
  Proposition  (`kaehlerHomEquivDerivation`).
* Section 3: Definition  (`SecondaryDerivation` and its tensor
  identities `map_one_tmul_mul`, `map_mul_tmul_one`, `map_tmul`), Remark 3.2
  (`map_one_tmul_one`, `map_algebraMap_tmul_algebraMap`, `toDerivation`), Remark 3.3
  (`baseEquivDerivation`), and Example  (`polyEvenSubalgebra`,
  `polyEvenInclusion`, `polySecondaryDerivation`, `polySecondaryDerivation_ne_zero`).

## Formalization Notes

None.
-/

public section

noncomputable section

open TensorProduct

namespace Papers.arxiv_2302_11620

open scoped Polynomial

section UniversalDerivation

section UniversalDef

universe v u₁ u₂ u₃

variable {k : Type u₁} {A : Type u₂} {M : Type u₃}
variable [CommRing k] [CommRing A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- A `k`-derivation `d : Derivation k A M` is universal for target modules in universe `v` if
every `k`-derivation `δ : Derivation k A N` into an `A`-module `N : Type v` factors uniquely as
`φ.compDer d = δ` for an `A`-linear map `φ : M →ₗ[A] N`. -/
def IsUniversalDerivationIn (d : Derivation k A M) : Prop :=
  ∀ (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (δ : Derivation k A N), ∃! φ : M →ₗ[A] N, φ.compDer d = δ

/-- Definitional unfolding of `IsUniversalDerivationIn`. -/
theorem isUniversalDerivationIn_def (d : Derivation k A M) :
    IsUniversalDerivationIn.{v} d =
      (∀ (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
        (δ : Derivation k A N), ∃! φ : M →ₗ[A] N, φ.compDer d = δ) := by
  unfold IsUniversalDerivationIn
  rfl

/-- Characterization of `IsUniversalDerivationIn`. -/
theorem isUniversalDerivationIn_iff (d : Derivation k A M) :
    IsUniversalDerivationIn.{v} d ↔
      ∀ (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
        (δ : Derivation k A N), ∃! φ : M →ₗ[A] N, φ.compDer d = δ := by
  rw [isUniversalDerivationIn_def]

/-- Extract the unique `A`-linear factorization of a derivation through a universal derivation. -/
theorem IsUniversalDerivationIn.existsUnique {d : Derivation k A M}
    (hd : IsUniversalDerivationIn.{v} d)
    (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (δ : Derivation k A N) :
    ∃! φ : M →ₗ[A] N, φ.compDer d = δ :=
  (isUniversalDerivationIn_iff d).mp hd N δ

/-- Every derivation satisfying `Derivation.IsKaehlerDifferential` is universal in every target
universe `v`. -/
theorem isUniversalDerivationIn_of_isKaehlerDifferential {d : Derivation k A M}
    (hd : d.IsKaehlerDifferential) :
    IsUniversalDerivationIn.{v} d := by
  rw [isUniversalDerivationIn_iff]
  exact fun _ _ _ _ _ δ ↦ hd.existsUnique_linearMap δ

end UniversalDef

section KaehlerUniversal

universe v u₁ u₂

/-- The canonical Kähler differential `KaehlerDifferential.D k A : A → Ω[A⁄k]` satisfies both
`Derivation.IsKaehlerDifferential` and `IsUniversalDerivationIn`. -/
theorem kaehlerD_isUniversalDerivation (k : Type u₁) (A : Type u₂)
    [CommRing k] [CommRing A] [Algebra k A] :
    (KaehlerDifferential.D k A).IsKaehlerDifferential ∧
      IsUniversalDerivationIn.{v} (KaehlerDifferential.D k A) :=
  ⟨KaehlerDifferential.D_isKaehlerDifferential k A,
    isUniversalDerivationIn_of_isKaehlerDifferential
      (KaehlerDifferential.D_isKaehlerDifferential k A)⟩

end KaehlerUniversal

section SameUniverse

universe u₁

variable {k : Type*} {A M : Type u₁} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- When `A` and `M` live in the same universe `u`, `IsUniversalDerivationIn.{u} d` is equivalent
to `d.IsKaehlerDifferential`. -/
theorem isUniversalDerivationIn_iff_isKaehlerDifferential (d : Derivation k A M) :
    IsUniversalDerivationIn.{u₁} d ↔ d.IsKaehlerDifferential := by
  rw [Derivation.isKaehlerDifferential_iff_forall_bijective, isUniversalDerivationIn_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact Iff.symm (Function.bijective_iff_existsUnique _)

end SameUniverse

section HomEquiv

variable (k A M : Type*) [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Canonical `A`-linear isomorphism `(Ω[A⁄k] →ₗ[A] M) ≃ₗ[A] Derivation k A M` given by
precomposition with `KaehlerDifferential.D k A`. -/
def kaehlerHomEquivDerivation :
    (Ω[A⁄k] →ₗ[A] M) ≃ₗ[A] Derivation k A M :=
  KaehlerDifferential.linearMapEquivDerivation k A

/-- Definitional unfolding of `kaehlerHomEquivDerivation`. -/
theorem kaehlerHomEquivDerivation_def :
    kaehlerHomEquivDerivation k A M = KaehlerDifferential.linearMapEquivDerivation k A := by
  unfold kaehlerHomEquivDerivation
  rfl

end HomEquiv

section HomEquivSimp

variable {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

@[simp]
theorem kaehlerHomEquivDerivation_apply (f : Ω[A⁄k] →ₗ[A] M) :
    kaehlerHomEquivDerivation k A M f = f.compDer (KaehlerDifferential.D k A) := by
  rw [kaehlerHomEquivDerivation_def]
  rfl

@[simp]
theorem kaehlerHomEquivDerivation_symm_apply (δ : Derivation k A M) :
    (kaehlerHomEquivDerivation k A M).symm δ = δ.liftKaehlerDifferential := by
  rw [kaehlerHomEquivDerivation_def]
  rfl

end HomEquivSimp

end UniversalDerivation

section SecondaryDerivationDef

/-- A secondary derivation of a commutative triple `(A, B, ε)` over `k` with values in an
`A`-module `M` is a `k`-linear map `B ⊗[k] A →ₗ[k] M` satisfying the secondary Leibniz rule
`D ((α * β) ⊗ₜ (a * b)) = (a * ε α) • D (β ⊗ₜ b) + (b * ε β) • D (α ⊗ₜ a)` and the
secondary factor-2 identity `D (α ⊗ₜ 1) + D (α ⊗ₜ 1) = D (1 ⊗ₜ ε α)`. -/
structure SecondaryDerivation (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (ε : B →ₐ[k] A) (M : Type*)
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] where
  /-- The underlying `k`-linear map `B ⊗[k] A →ₗ[k] M`. -/
  toLinearMap : (B ⊗[k] A) →ₗ[k] M
  /-- The secondary Leibniz rule on products of elementary tensors. -/
  protected map_mul' (α β : B) (a b : A) :
    toLinearMap ((α * β) ⊗ₜ[k] (a * b)) =
      (a * ε α) • toLinearMap (β ⊗ₜ[k] b) + (b * ε β) • toLinearMap (α ⊗ₜ[k] a)
  /-- The secondary factor-2 compatibility relation. -/
  protected map_two_tmul_one' (α : B) :
    toLinearMap (α ⊗ₜ[k] 1) + toLinearMap (α ⊗ₜ[k] 1) = toLinearMap (1 ⊗ₜ[k] ε α)

namespace SecondaryDerivation

section Basic

variable {k A B M : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Canonical `FunLike` instance on `SecondaryDerivation`. -/
instance instFunLike :
    FunLike (SecondaryDerivation k A B ε M) (B ⊗[k] A) M where
  coe D := D.toLinearMap
  coe_injective D₁ D₂ h := by
    cases D₁
    cases D₂
    congr
    exact DFunLike.coe_injective h

/-- `LinearMapClass` instance on `SecondaryDerivation` over `k`. -/
instance instLinearMapClass :
    LinearMapClass (SecondaryDerivation k A B ε M) k (B ⊗[k] A) M where
  map_add D := D.toLinearMap.map_add
  map_smulₛₗ D := D.toLinearMap.map_smul

/-- Coercing the underlying linear map of a secondary derivation recovers the secondary derivation
as a function. -/
@[simp]
theorem coe_toLinearMap (D : SecondaryDerivation k A B ε M) :
    ⇑D.toLinearMap = D :=
  rfl

/-- Applying the underlying linear map of `D` equals applying `D`. -/
theorem toLinearMap_apply (D : SecondaryDerivation k A B ε M) (x : B ⊗[k] A) :
    D.toLinearMap x = D x :=
  rfl

/-- Coercion of secondary derivations to functions is injective. -/
theorem coe_injective :
    Function.Injective (fun D : SecondaryDerivation k A B ε M ↦ (D : B ⊗[k] A → M)) :=
  DFunLike.coe_injective

/-- Two secondary derivations are equal if they agree pointwise on `B ⊗[k] A`. -/
@[ext]
theorem ext {D₁ D₂ : SecondaryDerivation k A B ε M} (h : ∀ x, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

protected theorem map_add (D : SecondaryDerivation k A B ε M) (x y : B ⊗[k] A) :
    D (x + y) = D x + D y :=
  _root_.map_add D x y

protected theorem map_zero (D : SecondaryDerivation k A B ε M) : D 0 = 0 :=
  _root_.map_zero D

protected theorem map_smul (D : SecondaryDerivation k A B ε M) (r : k) (x : B ⊗[k] A) :
    D (r • x) = r • D x :=
  _root_.map_smul D r x

/-- Secondary Leibniz rule on products of elementary tensors `(α * β) ⊗ₜ[k] (a * b)`. -/
@[simp]
theorem map_tmul_mul (D : SecondaryDerivation k A B ε M) (α β : B) (a b : A) :
    D ((α * β) ⊗ₜ[k] (a * b)) =
      (a * ε α) • D (β ⊗ₜ[k] b) + (b * ε β) • D (α ⊗ₜ[k] a) :=
  D.map_mul' α β a b

/-- Secondary factor-2 identity `D (α ⊗ₜ 1) + D (α ⊗ₜ 1) = D (1 ⊗ₜ ε α)`. -/
@[simp]
theorem map_two_tmul_one (D : SecondaryDerivation k A B ε M) (α : B) :
    D (α ⊗ₜ[k] 1) + D (α ⊗ₜ[k] 1) = D (1 ⊗ₜ[k] ε α) :=
  D.map_two_tmul_one' α

/-- Full secondary Leibniz rule on `B ⊗[k] A` with respect to `RingTheory.tripleMulHom`. -/
@[simp]
theorem map_mul_tensor (D : SecondaryDerivation k A B ε M) (x y : B ⊗[k] A) :
    D (x * y) =
      RingTheory.tripleMulHom k A B ε x • D y + RingTheory.tripleMulHom k A B ε y • D x := by
  refine TensorProduct.inductionOn x ?_ ?_
  swap
  · intro x₁ x₂ hx₁ hx₂
    rw [add_mul, map_add, map_add, map_add, add_smul, smul_add, hx₁, hx₂, add_add_add_comm]
  intro α a
  refine TensorProduct.inductionOn y ?_ ?_
  swap
  · intro y₁ y₂ hy₁ hy₂
    rw [mul_add, map_add, map_add, map_add, smul_add, add_smul, hy₁, hy₂, add_add_add_comm]
  intro β b
  rw [Algebra.TensorProduct.tmul_mul_tmul, D.map_tmul_mul,
    RingTheory.tripleMulHom_tmul_comm, RingTheory.tripleMulHom_tmul_comm]

/-- A secondary derivation sends `1 ⊗ₜ[k] 1` to `0`. -/
@[simp]
theorem map_one_tmul_one (D : SecondaryDerivation k A B ε M) : D (1 ⊗ₜ[k] 1) = 0 := by
  have h := D.map_tmul_mul 1 1 1 1
  rw [mul_one, _root_.map_one, mul_one, one_smul] at h
  exact left_eq_add.mp h

/-- A secondary derivation vanishes on `(1 : B ⊗[k] A)`. -/
@[simp]
theorem map_one (D : SecondaryDerivation k A B ε M) : D 1 = 0 := by
  rw [Algebra.TensorProduct.one_def, D.map_one_tmul_one]

/-- Restriction of a secondary derivation to `1 ⊗ₜ[k] (-)` obeys the usual Leibniz rule. -/
theorem map_one_tmul_mul (D : SecondaryDerivation k A B ε M) (a b : A) :
    D (1 ⊗ₜ[k] (a * b)) = a • D (1 ⊗ₜ[k] b) + b • D (1 ⊗ₜ[k] a) := by
  have h := D.map_tmul_mul 1 1 a b
  simpa only [_root_.map_one, mul_one] using h

/-- Restriction of a secondary derivation to `(-) ⊗ₜ[k] 1` obeys the `ε`-twisted Leibniz rule. -/
theorem map_mul_tmul_one (D : SecondaryDerivation k A B ε M) (α β : B) :
    D ((α * β) ⊗ₜ[k] 1) = ε α • D (β ⊗ₜ[k] 1) + ε β • D (α ⊗ₜ[k] 1) := by
  have h := D.map_tmul_mul α β 1 1
  simpa only [mul_one, one_mul] using h

/-- Decomposition of a secondary derivation on an elementary tensor `α ⊗ₜ[k] a`. -/
theorem map_tmul (D : SecondaryDerivation k A B ε M) (α : B) (a : A) :
    D (α ⊗ₜ[k] a) = ε α • D (1 ⊗ₜ[k] a) + a • D (α ⊗ₜ[k] 1) := by
  have h := D.map_tmul_mul α 1 1 a
  simpa only [_root_.map_one, mul_one, one_mul] using h

/-- Vanishing of a secondary derivation on `algebraMap k B r ⊗ₜ[k] algebraMap k A s`. -/
@[simp]
theorem map_algebraMap_tmul_algebraMap (D : SecondaryDerivation k A B ε M) (r s : k) :
    D (algebraMap k B r ⊗ₜ[k] algebraMap k A s) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    D.map_one_tmul_one, smul_zero, smul_zero]

/-- Vanishing of a secondary derivation on `algebraMap k B r ⊗ₜ[k] 1`. -/
@[simp]
theorem map_algebraMap_tmul_one (D : SecondaryDerivation k A B ε M) (r : k) :
    D (algebraMap k B r ⊗ₜ[k] 1) = 0 := by
  rw [← _root_.map_one (algebraMap k A), D.map_algebraMap_tmul_algebraMap r 1]

/-- Vanishing of a secondary derivation on `1 ⊗ₜ[k] algebraMap k A s`. -/
@[simp]
theorem map_one_tmul_algebraMap (D : SecondaryDerivation k A B ε M) (s : k) :
    D (1 ⊗ₜ[k] algebraMap k A s) = 0 := by
  rw [← _root_.map_one (algebraMap k B), D.map_algebraMap_tmul_algebraMap 1 s]

/-- View a secondary derivation as a `k`-derivation on `B ⊗[k] A` with values in `M` equipped
with the `(B ⊗[k] A)`-module structure pulled back along `RingTheory.tripleMulHom k A B ε`. -/
def toDerivation (D : SecondaryDerivation k A B ε M) :
    @Derivation k (B ⊗[k] A) M inferInstance inferInstance inferInstance
      inferInstance (Module.compHom M (RingTheory.tripleMulHom k A B ε).toRingHom)
      inferInstance :=
  @Derivation.mk k (B ⊗[k] A) M _ _ _ _
    (Module.compHom M (RingTheory.tripleMulHom k A B ε).toRingHom) _
    D.toLinearMap D.map_one D.map_mul_tensor

/-- Pointwise evaluation of `D.toDerivation` agrees with `D`. -/
theorem toDerivation_apply (D : SecondaryDerivation k A B ε M) (x : B ⊗[k] A) :
    D.toDerivation x = D x := by
  unfold toDerivation
  rfl

end Basic

section AlgebraInstances

variable {k A B M : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Zero secondary derivation. -/
instance instZero : Zero (SecondaryDerivation k A B ε M) where
  zero :=
    { toLinearMap := 0
      map_mul' := fun _ _ _ _ ↦ by simp
      map_two_tmul_one' := fun _ ↦ by simp }

/-- Pointwise evaluation of the zero secondary derivation. -/
instance instIsZeroApply : IsZeroApply (SecondaryDerivation k A B ε M) where

/-- Inhabited instance on `SecondaryDerivation`. -/
instance instInhabited : Inhabited (SecondaryDerivation k A B ε M) :=
  ⟨0⟩

/-- Sum of two secondary derivations. -/
instance instAdd : Add (SecondaryDerivation k A B ε M) where
  add D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap + D₂.toLinearMap
      map_mul' := fun α β a b ↦ by
        simp only [LinearMap.add_apply, coe_toLinearMap, map_tmul_mul, smul_add]
        abel
      map_two_tmul_one' := fun α ↦ by
        simp only [LinearMap.add_apply, coe_toLinearMap]
        rw [add_add_add_comm, D₁.map_two_tmul_one, D₂.map_two_tmul_one] }

/-- Pointwise evaluation of a sum of secondary derivations. -/
instance instIsAddApply : IsAddApply (SecondaryDerivation k A B ε M) where

/-- Negation of a secondary derivation. -/
instance instNeg : Neg (SecondaryDerivation k A B ε M) where
  neg D :=
    { toLinearMap := -D.toLinearMap
      map_mul' := fun α β a b ↦ by
        simp only [LinearMap.neg_apply, coe_toLinearMap, map_tmul_mul, smul_neg, neg_add_rev,
          add_comm]
      map_two_tmul_one' := fun α ↦ by
        simp only [LinearMap.neg_apply, coe_toLinearMap]
        rw [← neg_add, D.map_two_tmul_one] }

/-- Pointwise evaluation of the negation of a secondary derivation. -/
instance instIsNegApply : IsNegApply (SecondaryDerivation k A B ε M) where

/-- Difference of two secondary derivations. -/
instance instSub : Sub (SecondaryDerivation k A B ε M) where
  sub D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap - D₂.toLinearMap
      map_mul' := fun α β a b ↦ by
        simp only [LinearMap.sub_apply, coe_toLinearMap, map_tmul_mul, smul_sub]
        abel
      map_two_tmul_one' := fun α ↦ by
        simp only [LinearMap.sub_apply, coe_toLinearMap]
        rw [sub_add_sub_comm, D₁.map_two_tmul_one, D₂.map_two_tmul_one] }

/-- Pointwise evaluation of a difference of secondary derivations. -/
instance instIsSubApply : IsSubApply (SecondaryDerivation k A B ε M) where

section Scalar

variable {S T : Type*}
  [Monoid S] [DistribMulAction S M] [SMulCommClass k S M] [SMulCommClass S A M]
  [Monoid T] [DistribMulAction T M] [SMulCommClass k T M] [SMulCommClass T A M]

/-- Scalar action on `SecondaryDerivation`. -/
instance instSMul : SMul S (SecondaryDerivation k A B ε M) where
  smul s D :=
    { toLinearMap := s • D.toLinearMap
      map_mul' := fun α β a b ↦ by
        simp only [LinearMap.smul_apply, coe_toLinearMap, map_tmul_mul, smul_add,
          smul_comm s (_ : A) (_ : M)]
      map_two_tmul_one' := fun α ↦ by
        simp only [LinearMap.smul_apply, coe_toLinearMap, ← smul_add, map_two_tmul_one] }

/-- Pointwise evaluation of scalar multiplication on secondary derivations. -/
instance instIsSMulApply : IsSMulApply S (SecondaryDerivation k A B ε M) where

/-- Scalar tower compatibility on `SecondaryDerivation`. -/
instance instIsScalarTower [SMul S T] [IsScalarTower S T M] :
    IsScalarTower S T (SecondaryDerivation k A B ε M) :=
  FunLike.isScalarTower

/-- Commuting scalar actions on `SecondaryDerivation`. -/
instance instSMulCommClass [SMulCommClass S T M] :
    SMulCommClass S T (SecondaryDerivation k A B ε M) :=
  FunLike.smulCommClass

end Scalar

/-- `AddCommGroup` instance on `SecondaryDerivation`. -/
instance instAddCommGroup : AddCommGroup (SecondaryDerivation k A B ε M) :=
  fast_instance% FunLike.addCommGroup

/-- `Module` instance on `SecondaryDerivation` for any compatible scalar ring `S`. -/
instance instModule {S : Type*} [Semiring S] [Module S M]
    [SMulCommClass k S M] [SMulCommClass S A M] :
    Module S (SecondaryDerivation k A B ε M) :=
  fast_instance% FunLike.module

/-- Coercion of `0 : SecondaryDerivation k A B ε M` to a function equals `0`. -/
protected theorem coe_zero :
    ⇑(0 : SecondaryDerivation k A B ε M) = 0 :=
  rfl

/-- Coercion of `D₁ + D₂` to a function equals `⇑D₁ + ⇑D₂`. -/
protected theorem coe_add (D₁ D₂ : SecondaryDerivation k A B ε M) :
    ⇑(D₁ + D₂) = ⇑D₁ + ⇑D₂ :=
  rfl

/-- Coercion of `-D` to a function equals `-⇑D`. -/
protected theorem coe_neg (D : SecondaryDerivation k A B ε M) :
    ⇑(-D) = -⇑D :=
  rfl

/-- Coercion of `D₁ - D₂` to a function equals `⇑D₁ - ⇑D₂`. -/
protected theorem coe_sub (D₁ D₂ : SecondaryDerivation k A B ε M) :
    ⇑(D₁ - D₂) = ⇑D₁ - ⇑D₂ :=
  rfl

/-- Coercion of `s • D` to a function equals `s • ⇑D`. -/
protected theorem coe_smul {S : Type*} [Monoid S] [DistribMulAction S M]
    [SMulCommClass k S M] [SMulCommClass S A M]
    (s : S) (D : SecondaryDerivation k A B ε M) :
    ⇑(s • D) = s • ⇑D :=
  rfl

end AlgebraInstances

section BaseReduction

variable {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

private def baseToDerivationFun
    (D : SecondaryDerivation k A k (Algebra.ofId k A) M) : Derivation k A M where
  toFun a := D (1 ⊗ₜ[k] a)
  map_add' a b := by rw [TensorProduct.tmul_add, map_add]
  map_smul' r a := by rw [TensorProduct.tmul_smul, map_smul, RingHom.id_apply]
  map_one_eq_zero' := D.map_one_tmul_one
  leibniz' a b := D.map_one_tmul_mul a b

private def derivationToBaseFun (δ : Derivation k A M) :
    SecondaryDerivation k A k (Algebra.ofId k A) M where
  toLinearMap := δ.toLinearMap.comp (Algebra.TensorProduct.lid k A).toLinearMap
  map_mul' r s a b := by
    change δ ((r * s) • (a * b)) =
      (a * Algebra.ofId k A r) • δ (s • b) + (b * Algebra.ofId k A s) • δ (r • a)
    have hsmul (t : k) (m : M) : t • m = algebraMap k A t • m := (algebraMap_smul A t m).symm
    simp only [Algebra.ofId_apply, δ.map_smul, δ.leibniz, smul_add, hsmul, smul_smul, map_mul]
    simp only [mul_comm, mul_left_comm]
  map_two_tmul_one' r := by
    change δ (r • 1) + δ (r • 1) = δ ((1 : k) • Algebra.ofId k A r)
    rw [Algebra.ofId_apply, δ.map_smul, δ.map_one_eq_zero, smul_zero, add_zero, one_smul,
      δ.map_algebraMap]

/-- Canonical `A`-linear isomorphism between secondary derivations of `(A, k, Algebra.ofId k A)`
and ordinary `k`-derivations `Derivation k A M`. -/
def baseEquivDerivation :
    SecondaryDerivation k A k (Algebra.ofId k A) M ≃ₗ[A] Derivation k A M where
  toFun := baseToDerivationFun
  invFun := derivationToBaseFun
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv D := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      change D (1 ⊗ₜ[k] (r • a)) = D (r ⊗ₜ[k] a)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
  right_inv δ := by
    ext a
    change δ ((1 : k) • a) = δ a
    rw [one_smul]

@[simp]
theorem baseEquivDerivation_apply (D : SecondaryDerivation k A k (Algebra.ofId k A) M) (a : A) :
    baseEquivDerivation D a = D (1 ⊗ₜ[k] a) := by
  unfold baseEquivDerivation
  rfl

@[simp]
theorem baseEquivDerivation_symm_apply (δ : Derivation k A M) (x : k ⊗[k] A) :
    (baseEquivDerivation (M := M)).symm δ x = δ (Algebra.TensorProduct.lid k A x) := by
  unfold baseEquivDerivation
  rfl

/-- Evaluating `baseEquivDerivation.symm δ` on an elementary tensor `r ⊗ₜ[k] a` yields
`r • δ a`. -/
theorem baseEquivDerivation_symm_tmul (δ : Derivation k A M) (r : k) (a : A) :
    (baseEquivDerivation (M := M)).symm δ (r ⊗ₜ[k] a) = r • δ a := by
  simp

end BaseReduction

end SecondaryDerivation

end SecondaryDerivationDef

section PolynomialExample

/-- The `k`-subalgebra `k[X^2]` inside the univariate polynomial algebra `k[X]`. -/
def polyEvenSubalgebra (k : Type*) [Field k] : Subalgebra k k[X] :=
  Algebra.adjoin k {Polynomial.X ^ 2}

/-- Definitional unfolding of `polyEvenSubalgebra`. -/
theorem polyEvenSubalgebra_def (k : Type*) [Field k] :
    polyEvenSubalgebra k = Algebra.adjoin k {Polynomial.X ^ 2} := by
  unfold polyEvenSubalgebra
  rfl

/-- Inclusion `k[X^2] →ₐ[k] k[X]` of the even polynomial subalgebra. -/
def polyEvenInclusion (k : Type*) [Field k] : polyEvenSubalgebra k →ₐ[k] k[X] :=
  (polyEvenSubalgebra k).val

/-- Definitional unfolding of `polyEvenInclusion`. -/
theorem polyEvenInclusion_def (k : Type*) [Field k] :
    polyEvenInclusion k = (polyEvenSubalgebra k).val := by
  unfold polyEvenInclusion
  rfl

@[simp]
theorem polyEvenInclusion_apply (k : Type*) [Field k] (g : polyEvenSubalgebra k) :
    polyEvenInclusion k g = (g : k[X]) := by
  unfold polyEvenInclusion
  rfl

/-- The monomial `X^2` belongs to `polyEvenSubalgebra k`. -/
theorem X_sq_mem_polyEvenSubalgebra (k : Type*) [Field k] :
    Polynomial.X ^ 2 ∈ polyEvenSubalgebra k := by
  rw [polyEvenSubalgebra_def]
  exact Algebra.subset_adjoin rfl

private def polySecondaryBilinear (k : Type*) [Field k] :
    polyEvenSubalgebra k →ₗ[k] k[X] →ₗ[k] k[X] where
  toFun g :=
    { toFun := fun h ↦
        (g : k[X]) * Polynomial.derivative h +
          h * ((2 : k)⁻¹ • Polynomial.derivative (g : k[X]))
      map_add' := fun h₁ h₂ ↦ by
        rw [map_add, mul_add, add_mul]
        abel
      map_smul' := fun c h ↦ by
        rw [Polynomial.derivative_smul, mul_smul_comm, smul_mul_assoc, ← smul_add,
          RingHom.id_apply] }
  map_add' g₁ g₂ := by
    refine LinearMap.ext fun h ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Subalgebra.coe_add,
      add_mul, map_add, smul_add, mul_add]
    abel
  map_smul' c g := by
    refine LinearMap.ext fun h ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
      smul_mul_assoc, Polynomial.derivative_smul, smul_comm (2 : k)⁻¹ c, mul_smul_comm,
      ← smul_add, RingHom.id_apply]

/-- Explicit secondary derivation on `(k[X], k[X^2], ι)` over a field `k` of characteristic zero,
sending `g ⊗ₜ h` to `g * h' + h * (2⁻¹ • g')`. -/
def polySecondaryDerivation (k : Type*) [Field k] [CharZero k] :
    SecondaryDerivation k k[X] (polyEvenSubalgebra k) (polyEvenInclusion k) k[X] where
  toLinearMap := TensorProduct.lift (polySecondaryBilinear k)
  map_mul' g₁ g₂ h₁ h₂ := by
    simp only [TensorProduct.lift.tmul, polySecondaryBilinear, LinearMap.coe_mk, AddHom.coe_mk,
      Subalgebra.coe_mul, polyEvenInclusion_apply, smul_eq_mul, Polynomial.smul_eq_C_mul]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
    ring
  map_two_tmul_one' g := by
    simp only [TensorProduct.lift.tmul, polySecondaryBilinear, LinearMap.coe_mk, AddHom.coe_mk,
      Polynomial.derivative_one, mul_zero, zero_add, one_mul, OneMemClass.coe_one,
      polyEvenInclusion_apply, smul_zero, add_zero]
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

@[simp]
theorem polySecondaryDerivation_tmul (k : Type*) [Field k] [CharZero k]
    (g : polyEvenSubalgebra k) (h : k[X]) :
    polySecondaryDerivation k (g ⊗ₜ[k] h) =
      (g : k[X]) * Polynomial.derivative h +
        h * ((2 : k)⁻¹ • Polynomial.derivative (g : k[X])) := by
  change (polySecondaryDerivation k).toLinearMap (g ⊗ₜ[k] h) = _
  unfold polySecondaryDerivation
  simp [polySecondaryBilinear]

/-- Evaluating `polySecondaryDerivation k` on `g ⊗ₜ[k] 1` gives `2⁻¹ • g'`. -/
theorem polySecondaryDerivation_tmul_one (k : Type*) [Field k] [CharZero k]
    (g : polyEvenSubalgebra k) :
    polySecondaryDerivation k (g ⊗ₜ[k] 1) =
      (2 : k)⁻¹ • Polynomial.derivative (g : k[X]) := by
  simp

/-- Evaluating `polySecondaryDerivation k` on `1 ⊗ₜ[k] h` gives `h'`. -/
theorem polySecondaryDerivation_one_tmul (k : Type*) [Field k] [CharZero k] (h : k[X]) :
    polySecondaryDerivation k (1 ⊗ₜ[k] h) = Polynomial.derivative h := by
  simp

/-- Evaluating `polySecondaryDerivation k` on `X^2 ⊗ₜ[k] 1` yields `X`. -/
theorem polySecondaryDerivation_X_sq_tmul_one (k : Type*) [Field k] [CharZero k] :
    polySecondaryDerivation k
        (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] 1) =
      Polynomial.X := by
  rw [polySecondaryDerivation_tmul_one]
  change (2 : k)⁻¹ • Polynomial.derivative (Polynomial.X ^ 2 : k[X]) = Polynomial.X
  rw [Polynomial.derivative_pow, Nat.cast_ofNat, pow_one, Polynomial.derivative_X, mul_one,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ two_ne_zero, Polynomial.C_1, one_mul]

/-- `polySecondaryDerivation k` is nonzero, witnessing nontriviality of secondary derivations
for `(k[X], k[X^2], ι)`. -/
theorem polySecondaryDerivation_ne_zero (k : Type*) [Field k] [CharZero k] :
    polySecondaryDerivation k ≠ 0 := by
  intro hzero
  have hX := congrArg (fun D ↦ D (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] 1))
    hzero
  rw [polySecondaryDerivation_X_sq_tmul_one, SecondaryDerivation.coe_zero] at hX
  exact Polynomial.X_ne_zero hX

/-- Nontriviality witness for the `A`-module of secondary derivations on `(k[X], k[X^2], ι)`. -/
theorem polySecondaryDerivation_nontrivial (k : Type*) [Field k] [CharZero k] :
    Nontrivial
      (SecondaryDerivation k k[X] (polyEvenSubalgebra k) (polyEvenInclusion k) k[X]) :=
  ⟨⟨polySecondaryDerivation k, 0, polySecondaryDerivation_ne_zero k⟩⟩

end PolynomialExample

end Papers.arxiv_2302_11620
