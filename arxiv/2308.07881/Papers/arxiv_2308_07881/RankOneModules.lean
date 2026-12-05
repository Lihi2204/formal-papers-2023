/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Samuel A. Lopes,
   Eduardo M. Mendonça, "Representations of Smith algebras which are free over the Cartan
   subalgebra", arXiv:2308.07881, https://arxiv.org/abs/2308.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.030. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2308_07881.CategoryU

/-!
# Torus Twists, Canonical Rank-One Modules $A_C(X)$, and the Skeleton of $\mathfrak{U}_1$

Formalization of the second half of Section 3.1 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`): torus twist autoequivalences $\mathsf{F}_\lambda$, the canonical rank-one
Cartan-free modules $A_C(X)$, their central character and endomorphism algebra
$\mathrm{End}_{\mathcal{S}_u}(A_C(X)) \simeq k$, classification of objects in $\mathfrak{U}_1$,
and the explicit skeleton $\{\mathsf{F}_\lambda A_C(X)\}$.

## Main declarations

* `torusTwist_cartanHom`, `TorusTwistMod`, `torusTwistFunctor`, `torusTwistFunctorCompIso`,
  `torusTwistEquivalence`: torus twist autoequivalences $\mathsf{F}_\lambda$.
* `acxQ`, `acxP`, `acxP_comp_mul_acxQ`, `acxQ_comp_mul_acxP`, `acxP_ne_zero`,
  `roots_acxP_comp_add_one`, `ACX`, `ACX.ofPoly`, `ACX.toPoly`, `ACX.casimir_smul`,
  `ACX.hasCentralCharacter`, `ACX.cartanLinearEquiv`, `ACX.instModuleFinite`, `ACX.endEquiv`,
  `ACX.isCartanFreeRankOne`: canonical rank-one models $A_C(X)$.
* `isCartanFreeRankOne_torusTwistMod_acx`, `isCartanFreeRankOne_iff_exists_torusTwistMod_acx`,
  `nonempty_linearEquiv_torusTwistMod_acx_iff`, `CategoryU1SkeletonIdx`, `CategoryU1Skeleton`,
  `categoryU1SkeletonFunctor`, `skeletal_categoryU1Skeleton`, `isSkeletonOf_categoryU1Skeleton`:
  classification of isomorphism classes and skeleton of $\mathfrak{U}_1$.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`, Section 3.1):
* Lines 393–405: `torusTwist_cartanHom`, `TorusTwistMod`, `torusTwistFunctor`,
  `torusTwistFunctorCompIso`, `torusTwistEquivalence`.
* `\label{D:ACX}`: `acxQ`, `acxP`, `ACX`, `ACX.ofPoly`, `ACX.toPoly`, `ACX.casimir_smul`,
  `ACX.isCartanFreeRankOne`, `ACX.instModuleFinite`, `ACX.endEquiv`.
* `\label{lem:almost-skeleton-of-U1}`: `isCartanFreeRankOne_iff_exists_torusTwistMod_acx`.
* `\label{lem:distinct-Ac's}`: `nonempty_linearEquiv_torusTwistMod_acx_iff`.
* `\label{cor:skeleton-U1}`: `CategoryU1SkeletonIdx`, `CategoryU1Skeleton`,
  `categoryU1SkeletonFunctor`, `isSkeletonOf_categoryU1Skeleton`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial CategoryTheory Algebra
open PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

universe u

private lemma comp_X_add_one_comp_X_sub_one {R : Type*} [CommRing R] (f : R[X]) :
    (f.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = f := by
  rw [Polynomial.comp_assoc]; simp [Polynomial.add_comp]

private lemma comp_X_sub_one_comp_X_add_one {R : Type*} [CommRing R] (f : R[X]) :
    (f.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = f := by
  rw [Polynomial.comp_assoc]; simp [Polynomial.sub_comp]

private lemma rankOne_equiv_apply {k : Type*} [Field k] {g : k[X]} {M : Type*}
    [AddCommGroup M] [Module (SmithAlgebra k g) M]
    (e : let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom; k[X] ≃ₗ[k[X]] M)
    (r : k[X]) : e r = cartanHom k g r • e 1 := by
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  have h : e (r • (1 : k[X])) = cartanHom k g r • e 1 := e.map_smul r 1
  simpa only [smul_eq_mul, mul_one] using h

/-! ### 1. Torus twist functors $\mathsf{F}_\lambda$ -/

section TorusTwistFunctor

/-- Every torus twist fixes the Cartan subalgebra pointwise. -/
@[simp, grind =]
theorem torusTwist_cartanHom (R : Type*) [CommRing R] (g : R[X]) (μ : Rˣ) (f : R[X]) :
    torusTwist R g μ (cartanHom R g f) = cartanHom R g f := by
  rw [cartanHom_def, ← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply,
    AlgEquiv.coe_toAlgHom, torusTwist_h]

/-- The `SmithAlgebra R g`-module `M` with action twisted by `torusTwist R g μ`. -/
@[expose, nolint unusedArguments]
def TorusTwistMod {R : Type*} [CommRing R] (_μ : Rˣ) (M : Type*) : Type _ := M

/-- Wrap an element of `M` into `TorusTwistMod μ M`. -/
@[expose] def TorusTwistMod.of {R : Type*} [CommRing R] (μ : Rˣ) {M : Type*} (m : M) :
    TorusTwistMod μ M := m

/-- Unwrap an element of `TorusTwistMod μ M` back to `M`. -/
@[expose] def TorusTwistMod.to {R : Type*} [CommRing R] {μ : Rˣ} {M : Type*}
    (m : TorusTwistMod μ M) : M := m

namespace TorusTwistMod

variable {R : Type*} [CommRing R] {g : R[X]} {μ : Rˣ} {M : Type*}

@[simp, grind =] theorem to_of (μ : Rˣ) (m : M) : (of μ m).to = m := rfl
@[simp, grind =] theorem of_to (m : TorusTwistMod μ M) : of μ m.to = m := rfl
@[ext] theorem ext {m₁ m₂ : TorusTwistMod μ M} (h : m₁.to = m₂.to) : m₁ = m₂ := h

section AddGroup

variable [AddCommGroup M]

/-- Additive group structure on `TorusTwistMod μ M`, inherited from `M`. -/
instance instAddCommGroup : AddCommGroup (TorusTwistMod μ M) := inferInstanceAs (AddCommGroup M)
/-- Base `R`-module structure on `TorusTwistMod μ M`, inherited from `M`. -/
instance instModuleBase [Module R M] : Module R (TorusTwistMod μ M) := inferInstanceAs (Module R M)
/-- Twisted `SmithAlgebra R g`-module structure on `TorusTwistMod μ M` via `torusTwist R g μ`. -/
instance instModule [Module (SmithAlgebra R g) M] :
    Module (SmithAlgebra R g) (TorusTwistMod μ M) :=
  Module.compHom M (torusTwist R g μ).toRingHom
/-- Scalar tower compatibility `R → SmithAlgebra R g → TorusTwistMod μ M`. -/
instance instIsScalarTower [Module R M] [Module (SmithAlgebra R g) M]
    [IsScalarTower R (SmithAlgebra R g) M] :
    IsScalarTower R (SmithAlgebra R g) (TorusTwistMod μ M) where
  smul_assoc r a m := by
    change torusTwist R g μ (r • a) • m.to = r • (torusTwist R g μ a • m.to)
    rw [map_smul, smul_assoc]

@[simp, grind =] theorem of_zero (μ : Rˣ) : of μ (0 : M) = 0 := rfl
@[simp, grind =] theorem of_add (μ : Rˣ) (m₁ m₂ : M) : of μ (m₁ + m₂) = of μ m₁ + of μ m₂ := rfl
@[simp, grind =] theorem to_zero : (0 : TorusTwistMod μ M).to = 0 := rfl
@[simp, grind =] theorem to_add (m₁ m₂ : TorusTwistMod μ M) : (m₁ + m₂).to = m₁.to + m₂.to := rfl
@[simp, grind =] theorem smul_base_of [Module R M] (μ : Rˣ) (r : R) (m : M) :
    r • of μ m = of μ (r • m) := rfl
@[simp, grind =] theorem to_smul_base [Module R M] (r : R) (m : TorusTwistMod μ M) :
    (r • m).to = r • m.to := rfl
@[simp, grind =] theorem smul_of [Module (SmithAlgebra R g) M] (μ : Rˣ) (a : SmithAlgebra R g)
    (m : M) : a • of μ m = of μ (torusTwist R g μ a • m) := rfl
@[simp, grind =] theorem to_smul [Module (SmithAlgebra R g) M] (a : SmithAlgebra R g)
    (m : TorusTwistMod μ M) : (a • m).to = torusTwist R g μ a • m.to := rfl

/-- Action of `x` on `TorusTwistMod μ M` scales the original action of `x` by `μ`. -/
theorem x_smul_of [Module R M] [Module (SmithAlgebra R g) M] [IsScalarTower R (SmithAlgebra R g) M]
    (μ : Rˣ) (m : M) : x R g • of μ m = of μ ((μ : R) • (x R g • m)) := by
  rw [smul_of, torusTwist_x, smul_assoc]

/-- Action of `y` on `TorusTwistMod μ M` scales the original action of `y` by `μ⁻¹`. -/
theorem y_smul_of [Module R M] [Module (SmithAlgebra R g) M] [IsScalarTower R (SmithAlgebra R g) M]
    (μ : Rˣ) (m : M) : y R g • of μ m = of μ (((μ⁻¹ : Rˣ) : R) • (y R g • m)) := by
  rw [smul_of, torusTwist_y, smul_assoc]

/-- Action of `cartanHom R g f` on `TorusTwistMod μ M` agrees with the original action. -/
theorem cartanHom_smul_of [Module (SmithAlgebra R g) M] (μ : Rˣ) (f : R[X]) (m : M) :
    cartanHom R g f • of μ m = of μ (cartanHom R g f • m) := by
  rw [smul_of, torusTwist_cartanHom]

/-- Action of `casimir R g u` on `TorusTwistMod μ M` agrees with the original action. -/
theorem casimir_smul_of [Module (SmithAlgebra R g) M] (μ : Rˣ) (u : R[X]) (m : M) :
    casimir R g u • of μ m = of μ (casimir R g u • m) := by
  rw [smul_of, torusTwist_casimir]

end AddGroup

/-- `TorusTwistMod.of μ` as an `R[X]`-linear equivalence for the restricted Cartan action. -/
def cartanLinearEquiv (μ : Rˣ) (M : Type*) [AddCommGroup M] [Module (SmithAlgebra R g) M] :
    let _ : Module R[X] M := Module.compHom M (cartanHom R g).toRingHom
    let _ : Module R[X] (TorusTwistMod μ M) :=
      Module.compHom (TorusTwistMod μ M) (cartanHom R g).toRingHom
    M ≃ₗ[R[X]] TorusTwistMod μ M :=
  let _ : Module R[X] M := Module.compHom M (cartanHom R g).toRingHom
  let _ : Module R[X] (TorusTwistMod μ M) :=
    Module.compHom (TorusTwistMod μ M) (cartanHom R g).toRingHom
  { toFun := of μ, invFun := TorusTwistMod.to, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun f m ↦ (cartanHom_smul_of μ f m).symm }

end TorusTwistMod

section Functor

variable (R : Type u) [CommRing R] (g : R[X])

/-- The torus twist endofunctor $\mathsf{F}_\mu$ on `ModuleCat (SmithAlgebra R g)`. -/
@[expose]
def torusTwistFunctor (μ : Rˣ) :
    ModuleCat.{u} (SmithAlgebra R g) ⥤ ModuleCat.{u} (SmithAlgebra R g) where
  obj M := ModuleCat.of (SmithAlgebra R g) (TorusTwistMod μ M)
  map f := ModuleCat.ofHom
    { toFun := fun m ↦ TorusTwistMod.of μ (f.hom m.to)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp, grind =]
theorem torusTwistFunctor_obj (μ : Rˣ) (M : ModuleCat.{u} (SmithAlgebra R g)) :
    (torusTwistFunctor R g μ).obj M = ModuleCat.of (SmithAlgebra R g) (TorusTwistMod μ M) := rfl

@[grind =]
theorem torusTwistFunctor_map_apply (μ : Rˣ) {M N : ModuleCat.{u} (SmithAlgebra R g)}
    (f : M ⟶ N) (m : TorusTwistMod μ M) :
    ((torusTwistFunctor R g μ).map f).hom m = TorusTwistMod.of μ (f.hom m.to) := rfl

/-- Composition natural isomorphism $\mathsf{F}_\mu \circ \mathsf{F}_\nu \cong \mathsf{F}_{\mu\nu}$.
-/
def torusTwistFunctorCompIso (μ ν : Rˣ) :
    torusTwistFunctor R g μ ⋙ torusTwistFunctor R g ν ≅ torusTwistFunctor R g (μ * ν) :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toModuleIso
      { toFun := fun m ↦
          TorusTwistMod.of (μ * ν) (TorusTwistMod.to (R := R) (μ := μ)
            (TorusTwistMod.to (R := R) (μ := ν) m))
        invFun := fun m ↦ TorusTwistMod.of ν (TorusTwistMod.of μ (TorusTwistMod.to (R := R) m))
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        map_smul' := fun a m ↦ by
          let m₀ : M := TorusTwistMod.to (R := R) (μ := μ) (TorusTwistMod.to (R := R) (μ := ν) m)
          change TorusTwistMod.of (μ * ν) (torusTwist R g μ (torusTwist R g ν a) • m₀) =
            TorusTwistMod.of (μ * ν) (torusTwist R g (μ * ν) a • m₀)
          rw [torusTwist_mul]; rfl })
    (fun _ ↦ by ext; rfl)

/-- Each torus twist functor $\mathsf{F}_\mu$ is an autoequivalence of
`ModuleCat (SmithAlgebra R g)`. -/
def torusTwistEquivalence (μ : Rˣ) :
    ModuleCat.{u} (SmithAlgebra R g) ≌ ModuleCat.{u} (SmithAlgebra R g) where
  functor := torusTwistFunctor R g μ
  inverse := torusTwistFunctor R g μ⁻¹
  unitIso := NatIso.ofComponents
    (fun M ↦ LinearEquiv.toModuleIso
      { toFun := fun m ↦ TorusTwistMod.of μ⁻¹ (TorusTwistMod.of μ m)
        invFun := fun m ↦
          TorusTwistMod.to (R := R) (μ := μ) (TorusTwistMod.to (R := R) (μ := μ⁻¹) m)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        map_smul' := fun a m ↦ by
          change TorusTwistMod.of μ⁻¹ (TorusTwistMod.of μ (a • m)) =
            TorusTwistMod.of μ⁻¹ (TorusTwistMod.of μ (torusTwist R g μ (torusTwist R g μ⁻¹ a) • m))
          rw [← torusTwist_symm, AlgEquiv.apply_symm_apply] })
    (fun _ ↦ by ext; rfl)
  counitIso := NatIso.ofComponents
    (fun M ↦ LinearEquiv.toModuleIso
      { toFun := fun m ↦
          TorusTwistMod.to (R := R) (μ := μ⁻¹) (TorusTwistMod.to (R := R) (μ := μ) m)
        invFun := fun m ↦ TorusTwistMod.of μ (TorusTwistMod.of μ⁻¹ m)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        map_smul' := fun a m ↦ by
          let m₀ : M := TorusTwistMod.to (R := R) (μ := μ⁻¹) (TorusTwistMod.to (R := R) (μ := μ) m)
          change torusTwist R g μ⁻¹ (torusTwist R g μ a) • m₀ = a • m₀
          rw [← torusTwist_symm, AlgEquiv.symm_apply_apply] })
    (fun _ ↦ by ext; rfl)
  functor_unitIso_comp _ := by ext; rfl

end Functor

end TorusTwistFunctor

/-! ### 2. Canonical rank-one modules $A_C(X)$ -/

section ACXSection

/-- The monic polynomial `Poly_X = ∏_{a ∈ X} (X - a)` associated to a multiset `X` of roots. -/
@[expose] def acxQ {k : Type*} [Field k] (X : Multiset k) : k[X] :=
  (X.map fun a ↦ Polynomial.X - Polynomial.C a).prod

/-- Definitional characterization of `acxQ`. -/
theorem acxQ_def {k : Type*} [Field k] (X : Multiset k) :
    acxQ X = (X.map fun a ↦ Polynomial.X - Polynomial.C a).prod := rfl

@[simp, grind =] theorem acxQ_zero {k : Type*} [Field k] : acxQ (0 : Multiset k) = 1 := by
  simp [acxQ_def]
theorem acxQ_add {k : Type*} [Field k] (X Y : Multiset k) : acxQ (X + Y) = acxQ X * acxQ Y := by
  simp [acxQ_def]
/-- `acxQ X` is monic for every multiset `X`. -/
theorem acxQ_monic {k : Type*} [Field k] (X : Multiset k) : (acxQ X).Monic :=
  Polynomial.monic_multiset_prod_of_monic X (fun a ↦ Polynomial.X - Polynomial.C a)
    fun a _ ↦ Polynomial.monic_X_sub_C a
/-- `acxQ X` is nonzero for every multiset `X`. -/
theorem acxQ_ne_zero {k : Type*} [Field k] (X : Multiset k) : acxQ X ≠ 0 := (acxQ_monic X).ne_zero
/-- The multiset of roots of `acxQ X` equals `X`. -/
@[simp, grind =] theorem roots_acxQ {k : Type*} [Field k] (X : Multiset k) : (acxQ X).roots = X :=
  Polynomial.roots_multiset_prod_X_sub_C X

/-- The complementary shifted polynomial
`acxP u C X = C u.leadingCoeff * ∏_{a ∈ R_{u+C} \ X} (X - (a + 1))`. -/
@[expose]
def acxP {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k) : k[X] :=
  Polynomial.C u.leadingCoeff *
    ((@HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
      (u + Polynomial.C C).roots X).map fun a ↦ Polynomial.X - Polynomial.C (a + 1)).prod

/-- Definitional characterization of `acxP`. -/
theorem acxP_def {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k) :
    acxP u C X = Polynomial.C u.leadingCoeff *
      ((@HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
        (u + Polynomial.C C).roots X).map fun a ↦ Polynomial.X - Polynomial.C (a + 1)).prod :=
  rfl

private lemma one_le_natDegree_of_delta_ne_zero {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) : 1 ≤ u.natDegree :=
  (delta_ne_zero_iff_one_le_natDegree k u).mp (hu.symm ▸ hg)

private lemma add_C_ne_zero_of_delta_ne_zero {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) : u + Polynomial.C C ≠ 0 := by
  have h1 := one_le_natDegree_of_delta_ne_zero hu hg
  have hdeg : (u + Polynomial.C C).natDegree = u.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)
  intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega

private lemma leadingCoeff_add_C_of_delta_ne_zero {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) :
    (u + Polynomial.C C).leadingCoeff = u.leadingCoeff := by
  have h1 := one_le_natDegree_of_delta_ne_zero hu hg
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at h1
  exact Polynomial.leadingCoeff_add_of_degree_lt' <| lt_of_le_of_lt Polynomial.degree_C_le <| by
    rw [Polynomial.degree_eq_natDegree hu0]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)

private lemma acxP_comp_add_one {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k) :
    (acxP u C X).comp (Polynomial.X + 1) =
      Polynomial.C u.leadingCoeff *
        acxQ (@HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
          (u + Polynomial.C C).roots X) := by
  classical
  rw [acxP_def, acxQ_def, Polynomial.mul_comp, Polynomial.C_comp]
  congr 1; rw [Polynomial.comp_eq_aeval, map_multiset_prod, Multiset.map_map]; congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.algebraMap_eq, map_add, map_one]; ring

/-- Fundamental factorization `(acxP u C X)(X + 1) * acxQ X = u + C`. -/
theorem acxP_comp_mul_acxQ {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    (acxP u C X).comp (Polynomial.X + 1) * acxQ X = u + Polynomial.C C := by
  classical
  rw [acxP_comp_add_one, mul_assoc, ← acxQ_add, tsub_add_cancel_of_le hX,
    ← leadingCoeff_add_C_of_delta_ne_zero hu hg C, acxQ_def]
  exact (IsAlgClosed.splits (u + Polynomial.C C)).eq_prod_roots.symm

/-- Reversed factorization `(acxQ X)(X - 1) * acxP u C X = (u + C)(X - 1)`. -/
theorem acxQ_comp_mul_acxP {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    (acxQ X).comp (Polynomial.X - 1) * acxP u C X =
      (u + Polynomial.C C).comp (Polynomial.X - 1) := by
  have h := congrArg (fun f : k[X] ↦ f.comp (Polynomial.X - 1)) (acxP_comp_mul_acxQ hu hg C X hX)
  rwa [Polynomial.mul_comp, comp_X_add_one_comp_X_sub_one, mul_comm] at h

/-- `acxP u C X` is nonzero whenever `g = delta k u ≠ 0` and `X ≤ (u + C).roots`. -/
theorem acxP_ne_zero {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) : acxP u C X ≠ 0 := fun h0 ↦ by
  have hprod := acxP_comp_mul_acxQ hu hg C X hX
  rw [h0, Polynomial.zero_comp, zero_mul] at hprod
  exact add_C_ne_zero_of_delta_ne_zero hu hg C hprod.symm

/-- The multiset of roots of `(acxP u C X)(X + 1)` equals `(u + C).roots - X`. -/
theorem roots_acxP_comp_add_one {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k) :
    ((acxP u C X).comp (Polynomial.X + 1)).roots =
      @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
        (u + Polynomial.C C).roots X := by
  classical
  have h1 := one_le_natDegree_of_delta_ne_zero hu hg
  have hlc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at h1)
  rw [acxP_comp_add_one, Polynomial.roots_C_mul _ hlc, roots_acxQ]

private lemma isSmithMatrixPair_acx {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    IsSmithMatrixPair k g
      (Matrix.of fun (_ _ : Fin 1) ↦ acxP u C X) (Matrix.of fun (_ _ : Fin 1) ↦ acxQ X) := by
  rw [isSmithMatrixPair_iff]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, acxQ_comp_mul_acxP hu hg C X hX,
    acxP_comp_mul_acxQ hu hg C X hX, Polynomial.add_comp, Polynomial.C_comp,
    add_sub_add_right_eq_sub, ← delta_apply, hu]

private def endFinOneAlgHom (k : Type*) [Field k] :
    Module.End k (Fin 1 → k[X]) →ₐ[k] Module.End k k[X] where
  toFun f :=
    { toFun := fun r ↦ f (fun _ ↦ r) 0
      map_add' := fun r₁ r₂ ↦ by
        change f ((fun _ ↦ r₁) + (fun _ ↦ r₂)) 0 = _; rw [map_add, Pi.add_apply]
      map_smul' := fun c r ↦ by
        change f (c • (fun _ ↦ r)) 0 = _; rw [map_smul, Pi.smul_apply, RingHom.id_apply] }
  map_one' := LinearMap.ext fun _ ↦ rfl
  map_mul' f g := LinearMap.ext fun r ↦ by
    change f (g (fun _ ↦ r)) 0 = f (fun _ ↦ g (fun _ ↦ r) 0) 0
    have heq : (fun _ : Fin 1 ↦ g (fun _ ↦ r) 0) = g (fun _ ↦ r) := funext fun i ↦ by
      fin_cases i; rfl
    rw [heq]
  map_zero' := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  commutes' _ := LinearMap.ext fun _ ↦ rfl

/-- The canonical rank-one Cartan-free `SmithAlgebra k g`-module $A_C(X)$, with underlying
`k[X]`-module `k[X]` and actions `x • r = r(X + 1) * acxQ X`, `y • r = r(X - 1) * acxP u C X`. -/
@[expose, nolint unusedArguments]
def ACX {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
    (_hu : delta k u = g) (_hg : g ≠ 0) (C : k) (X : Multiset k)
    (_hX : X ≤ (u + Polynomial.C C).roots) : Type _ := k[X]

namespace ACX

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  {hu : delta k u = g} {hg : g ≠ 0} {C : k} {X : Multiset k}
  {hX : X ≤ (u + Polynomial.C C).roots}

/-- Additive group structure on `ACX`, inherited from `k[X]`. -/
instance instAddCommGroup : AddCommGroup (ACX hu hg C X hX) := inferInstanceAs (AddCommGroup k[X])
/-- Base `k`-module structure on `ACX`, inherited from `k[X]`. -/
instance instModuleBase : Module k (ACX hu hg C X hX) := inferInstanceAs (Module k k[X])
/-- Algebra representation `SmithAlgebra k g →ₐ[k] Module.End k k[X]` defining `ACX`. -/
def actionHom (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) : SmithAlgebra k g →ₐ[k] Module.End k k[X] :=
  (endFinOneAlgHom k).comp (CartanMatrixMod.actionHom (isSmithMatrixPair_acx hu hg C X hX))
/-- `SmithAlgebra k g`-module structure on `ACX hu hg C X hX`. -/
instance instModule : Module (SmithAlgebra k g) (ACX hu hg C X hX) :=
  Module.compHom k[X] (actionHom hu hg C X hX).toRingHom
/-- Canonical `k`-linear equivalence from `k[X]` to `ACX hu hg C X hX`. -/
@[expose] def ofPoly (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) : k[X] ≃ₗ[k] ACX hu hg C X hX :=
  LinearEquiv.refl k k[X]
/-- Canonical `k`-linear equivalence from `ACX hu hg C X hX` to `k[X]`. -/
@[expose] def toPoly (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) : ACX hu hg C X hX ≃ₗ[k] k[X] :=
  (ofPoly hu hg C X hX).symm
/-- Scalar tower compatibility `k → SmithAlgebra k g → ACX hu hg C X hX`. -/
instance instIsScalarTower : IsScalarTower k (SmithAlgebra k g) (ACX hu hg C X hX) where
  smul_assoc c a v := by
    change actionHom hu hg C X hX (c • a) (toPoly hu hg C X hX v) =
      c • actionHom hu hg C X hX a (toPoly hu hg C X hX v)
    rw [map_smul, LinearMap.smul_apply]

@[simp, grind =] theorem toPoly_ofPoly (r : k[X]) :
    toPoly hu hg C X hX (ofPoly hu hg C X hX r) = r := rfl
@[simp, grind =] theorem ofPoly_toPoly (v : ACX hu hg C X hX) :
    ofPoly hu hg C X hX (toPoly hu hg C X hX v) = v := rfl
@[simp, grind =] theorem ofPoly_symm : (ofPoly hu hg C X hX).symm = toPoly hu hg C X hX := rfl
@[simp, grind =] theorem toPoly_symm : (toPoly hu hg C X hX).symm = ofPoly hu hg C X hX := rfl
@[ext] theorem ext {v₁ v₂ : ACX hu hg C X hX}
    (h : toPoly hu hg C X hX v₁ = toPoly hu hg C X hX v₂) : v₁ = v₂ :=
  (toPoly hu hg C X hX).injective h

@[simp, grind =] theorem toPoly_cartanHom_smul (f : k[X]) (v : ACX hu hg C X hX) :
    toPoly hu hg C X hX (cartanHom k g f • v) = f * toPoly hu hg C X hX v := by
  change CartanMatrixMod.actionHom (isSmithMatrixPair_acx hu hg C X hX) (cartanHom k g f)
    (fun _ ↦ toPoly hu hg C X hX v) 0 = _
  rw [CartanMatrixMod.actionHom_apply, CartanMatrixMod.toVec_cartanHom_smul]
  simp only [CartanMatrixMod.toVec_ofVec, Pi.smul_apply, smul_eq_mul]

@[simp, grind =] theorem toPoly_x_smul (v : ACX hu hg C X hX) :
    toPoly hu hg C X hX (x k g • v) = (toPoly hu hg C X hX v).comp (Polynomial.X + 1) * acxQ X := by
  change CartanMatrixMod.actionHom (isSmithMatrixPair_acx hu hg C X hX) (x k g)
    (fun _ ↦ toPoly hu hg C X hX v) 0 = _
  rw [CartanMatrixMod.actionHom_apply, CartanMatrixMod.toVec_x_smul]
  simp only [CartanMatrixMod.toVec_ofVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply]

@[simp, grind =] theorem toPoly_y_smul (v : ACX hu hg C X hX) :
    toPoly hu hg C X hX (y k g • v) =
      (toPoly hu hg C X hX v).comp (Polynomial.X - 1) * acxP u C X := by
  change CartanMatrixMod.actionHom (isSmithMatrixPair_acx hu hg C X hX) (y k g)
    (fun _ ↦ toPoly hu hg C X hX v) 0 = _
  rw [CartanMatrixMod.actionHom_apply, CartanMatrixMod.toVec_y_smul]
  simp only [CartanMatrixMod.toVec_ofVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply]

@[simp, grind =] theorem cartanHom_smul_ofPoly (f r : k[X]) :
    cartanHom k g f • ofPoly hu hg C X hX r = ofPoly hu hg C X hX (f * r) :=
  (toPoly hu hg C X hX).injective (by rw [toPoly_cartanHom_smul, toPoly_ofPoly, toPoly_ofPoly])
@[simp, grind =] theorem x_smul_ofPoly (r : k[X]) :
    x k g • ofPoly hu hg C X hX r = ofPoly hu hg C X hX (r.comp (Polynomial.X + 1) * acxQ X) :=
  (toPoly hu hg C X hX).injective (by rw [toPoly_x_smul, toPoly_ofPoly, toPoly_ofPoly])
@[simp, grind =] theorem y_smul_ofPoly (r : k[X]) :
    y k g • ofPoly hu hg C X hX r =
      ofPoly hu hg C X hX (r.comp (Polynomial.X - 1) * acxP u C X) :=
  (toPoly hu hg C X hX).injective (by rw [toPoly_y_smul, toPoly_ofPoly, toPoly_ofPoly])

/-- The Casimir element `casimir k g u` acts on `ACX hu hg C X hX` by scalar multiplication by `C`.
-/
@[simp, grind =] theorem casimir_smul (v : ACX hu hg C X hX) : casimir k g u • v = C • v := by
  apply (toPoly hu hg C X hX).injective
  rw [casimir_def, sub_smul, mul_smul, map_sub, toPoly_x_smul, toPoly_y_smul,
    toPoly_cartanHom_smul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
    comp_X_sub_one_comp_X_add_one, mul_assoc, acxP_comp_mul_acxQ hu hg C X hX]; ring

/-- `ACX hu hg C X hX` admits the central character `centralCharOfCasimir k hu C`. -/
theorem hasCentralCharacter :
    HasCentralCharacter k (ACX hu hg C X hX) (centralCharOfCasimir k hu C) := by
  rw [hasCentralCharacter_iff_casimir_smul hu, centralCharOfCasimir_casimir]; exact casimir_smul

/-- `ofPoly` as a `k[X]`-linear equivalence for the restricted Cartan action on `ACX`. -/
def cartanLinearEquiv (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    let _ : Module k[X] (ACX hu hg C X hX) :=
      Module.compHom (ACX hu hg C X hX) (cartanHom k g).toRingHom
    k[X] ≃ₗ[k[X]] ACX hu hg C X hX :=
  let _ : Module k[X] (ACX hu hg C X hX) :=
    Module.compHom (ACX hu hg C X hX) (cartanHom k g).toRingHom
  { (ofPoly hu hg C X hX).toAddEquiv with map_smul' := fun f r ↦ (cartanHom_smul_ofPoly f r).symm }

/-- `ACX hu hg C X hX` is finitely generated (cyclic, generated by `ofPoly 1`) over
`SmithAlgebra k g`. -/
instance instModuleFinite : Module.Finite (SmithAlgebra k g) (ACX hu hg C X hX) := by
  rw [Module.finite_def]
  have htop : Submodule.span (SmithAlgebra k g) {ofPoly hu hg C X hX 1} = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by
      have hv : v = cartanHom k g (toPoly hu hg C X hX v) • ofPoly hu hg C X hX 1 := by
        rw [cartanHom_smul_ofPoly, mul_one, ofPoly_toPoly]
      rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [← htop]; exact Submodule.fg_span (Set.finite_singleton _)

/-- The `SmithAlgebra k g`-endomorphisms of `ACX hu hg C X hX` are precisely scalar multiples of
the identity. -/
@[expose] def endEquiv (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    (ACX hu hg C X hX →ₗ[SmithAlgebra k g] ACX hu hg C X hX) ≃ₗ[k] k where
  toFun φ := (toPoly hu hg C X hX (φ (ofPoly hu hg C X hX 1))).coeff 0
  invFun c := c • LinearMap.id
  map_add' _ _ := by simp only [LinearMap.add_apply, map_add, Polynomial.coeff_add]
  map_smul' _ _ := by
    simp only [LinearMap.smul_apply, map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      smul_eq_mul, RingHom.id_apply]
  left_inv φ := by
    set f : k[X] := toPoly hu hg C X hX (φ (ofPoly hu hg C X hX 1))
    have hφ : ∀ r : k[X], φ (ofPoly hu hg C X hX r) = ofPoly hu hg C X hX (r * f) := fun r ↦ by
      have hr : ofPoly hu hg C X hX r = cartanHom k g r • ofPoly hu hg C X hX 1 := by
        rw [cartanHom_smul_ofPoly, mul_one]
      rw [hr, map_smul, ← ofPoly_toPoly (φ (ofPoly hu hg C X hX 1)), cartanHom_smul_ofPoly]
    have hx_eq : f.comp (Polynomial.X + 1) * acxQ X = acxQ X * f := by
      have h1 := congrArg (toPoly hu hg C X hX) (φ.map_smul (x k g) (ofPoly hu hg C X hX 1))
      rw [x_smul_ofPoly, Polynomial.one_comp, one_mul, hφ, toPoly_ofPoly, toPoly_x_smul] at h1
      exact h1.symm
    have hshift : f.comp (Polynomial.X + 1) = f :=
      mul_right_cancel₀ (acxQ_ne_zero X) (by rw [hx_eq, mul_comm])
    have hdelta0 : delta k f = 0 := by
      have hsub := congrArg (fun p : k[X] ↦ p.comp (Polynomial.X - 1)) hshift
      rw [comp_X_add_one_comp_X_sub_one] at hsub; rw [delta_apply, ← hsub, sub_self]
    obtain ⟨c, hc⟩ := (delta_eq_zero_iff k f).mp hdelta0
    refine LinearMap.ext fun v ↦ ?_
    change f.coeff 0 • v = φ v
    rw [hc, Polynomial.coeff_C_zero, ← ofPoly_toPoly v, hφ, hc, ← map_smul]; congr 1
    rw [Polynomial.smul_eq_C_mul, mul_comm]
  right_inv _ := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, toPoly_ofPoly,
      Polynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_C_zero]

@[simp, grind =] theorem endEquiv_apply
    (φ : ACX hu hg C X hX →ₗ[SmithAlgebra k g] ACX hu hg C X hX) :
    endEquiv hu hg C X hX φ = (toPoly hu hg C X hX (φ (ofPoly hu hg C X hX 1))).coeff 0 := rfl
@[simp, grind =] theorem endEquiv_symm_apply (c : k) :
    (endEquiv hu hg C X hX).symm c = c • LinearMap.id := rfl

end ACX

/-- Every module `ACX hu hg C X hX` belongs to `isCartanFreeRankOne k g`. -/
theorem ACX.isCartanFreeRankOne {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    Papers.arxiv_2308_07881.isCartanFreeRankOne k g
      (ModuleCat.of (SmithAlgebra k g) (ACX hu hg C X hX)) :=
  (isCartanFreeRankOne_iff_nonempty_linearEquiv k g _).mpr ⟨ACX.cartanLinearEquiv hu hg C X hX⟩

end ACXSection

/-! ### 3. Classification and skeleton of $\mathfrak{U}_1$ -/

section ClassificationAndSkeleton

/-- Every torus-twisted module `TorusTwistMod lam (ACX hu hg C X hX)` lies in
`isCartanFreeRankOne k g`. -/
theorem isCartanFreeRankOne_torusTwistMod_acx {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (lam : kˣ) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    isCartanFreeRankOne k g
      (ModuleCat.of (SmithAlgebra k g) (TorusTwistMod lam (ACX hu hg C X hX))) := by
  rw [isCartanFreeRankOne_iff_nonempty_linearEquiv]
  let _ : Module k[X] (ACX hu hg C X hX) :=
    Module.compHom (ACX hu hg C X hX) (cartanHom k g).toRingHom
  let _ : Module k[X] (TorusTwistMod lam (ACX hu hg C X hX)) :=
    Module.compHom (TorusTwistMod lam (ACX hu hg C X hX)) (cartanHom k g).toRingHom
  exact ⟨(ACX.cartanLinearEquiv hu hg C X hX).trans (TorusTwistMod.cartanLinearEquiv lam _)⟩

/-- Every object of $\mathfrak{U}_1$ is isomorphic to a torus twist $\mathsf{F}_\lambda A_C(X)$,
and conversely. -/
theorem isCartanFreeRankOne_iff_exists_torusTwistMod_acx {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (M : ModuleCat.{u} (SmithAlgebra k g)) :
    isCartanFreeRankOne k g M ↔
      ∃ (lam : kˣ) (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots),
        Nonempty (M ≃ₗ[SmithAlgebra k g] TorusTwistMod lam (ACX hu hg C X hX)) := by
  refine ⟨fun hM ↦ ?_, fun ⟨lam, C, X, hX, ⟨e⟩⟩ ↦ isCartanFreeRankOne_of_linearEquiv
    (M := ModuleCat.of (SmithAlgebra k g) (TorusTwistMod lam (ACX hu hg C X hX)))
    (N := M) e.symm (isCartanFreeRankOne_torusTwistMod_acx hu hg lam C X hX)⟩
  rw [isCartanFreeRankOne_iff_nonempty_linearEquiv] at hM
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  let _ : Module k M := Module.compHom M (algebraMap k (SmithAlgebra k g))
  let _ : IsScalarTower k (SmithAlgebra k g) M :=
    ⟨fun c a m ↦ by
      change (c • a) • m = algebraMap k (SmithAlgebra k g) c • (a • m)
      rw [Algebra.smul_def, mul_smul]⟩
  rcases hM with ⟨e⟩
  set b : M := e 1; set p : k[X] := e.symm (y k g • b); set q : k[X] := e.symm (x k g • b)
  have hp : y k g • b = cartanHom k g p • b := by
    rw [← rankOne_equiv_apply e, LinearEquiv.apply_symm_apply]
  have hq : x k g • b = cartanHom k g q • b := by
    rw [← rankOne_equiv_apply e, LinearEquiv.apply_symm_apply]
  obtain ⟨⟨χ, hχ, _⟩, hformula⟩ := existsUnique_centralCharacter_of_rankOne hu e hp hq
  set C : k := χ ⟨casimir k g u, casimir_mem_center hu⟩
  have hprod : p.comp (Polynomial.X + 1) * q = u + Polynomial.C C :=
    (eq_sub_iff_add_eq'.mp (hformula χ hχ)).symm
  have hne0 := add_C_ne_zero_of_delta_ne_zero hu hg C
  have hq0 : q ≠ 0 := fun h0 ↦ hne0 (by rw [← hprod, h0, mul_zero])
  have hpcomp0 : p.comp (Polynomial.X + 1) ≠ 0 := fun h0 ↦ hne0 (by rw [← hprod, h0, zero_mul])
  let lam : kˣ := Units.mk0 q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq0)
  let X : Multiset k := q.roots
  have hX : X ≤ (u + Polynomial.C C).roots := by
    rw [← hprod, Polynomial.roots_mul (mul_ne_zero hpcomp0 hq0)]; exact Multiset.le_add_left _ _
  have hq_eq : q = Polynomial.C (lam : k) * acxQ X := by
    simpa only [lam, Units.val_mk0, acxQ_def, X] using (IsAlgClosed.splits q).eq_prod_roots
  have hp_eq : p = Polynomial.C ((lam⁻¹ : kˣ) : k) * acxP u C X := by
    have hmul : (Polynomial.C (lam : k) * p.comp (Polynomial.X + 1)) * acxQ X =
        (acxP u C X).comp (Polynomial.X + 1) * acxQ X := by
      rw [acxP_comp_mul_acxQ hu hg C X hX, ← hprod, hq_eq]; ring
    have hshift : p.comp (Polynomial.X + 1) =
        (Polynomial.C ((lam⁻¹ : kˣ) : k) * acxP u C X).comp (Polynomial.X + 1) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_right_cancel₀ (acxQ_ne_zero X) hmul,
        ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
    have hback := congrArg (fun f : k[X] ↦ f.comp (Polynomial.X - 1)) hshift
    rwa [comp_X_add_one_comp_X_sub_one, comp_X_add_one_comp_X_sub_one] at hback
  refine ⟨lam, C, X, hX, ⟨
    { toFun := fun m ↦ TorusTwistMod.of lam (ACX.ofPoly hu hg C X hX (e.symm m))
      invFun := fun v ↦ e (ACX.toPoly hu hg C X hX v.to)
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp
      map_smul' := fun a m ↦ ?_ }⟩⟩
  have hcart : ∀ (f : k[X]) (m : M),
      TorusTwistMod.of lam (ACX.ofPoly hu hg C X hX (e.symm (cartanHom k g f • m))) =
        cartanHom k g f • TorusTwistMod.of lam (ACX.ofPoly hu hg C X hX (e.symm m)) :=
    fun f m ↦ by
      rw [TorusTwistMod.cartanHom_smul_of, ACX.cartanHom_smul_ofPoly]
      congr 2; exact e.symm.map_smul f m
  induction a using induction_generators k g generalizing m with
  | hx =>
    set r : k[X] := e.symm m; have hmr : e r = m := e.apply_symm_apply m
    rw [← hmr, rankOne_equiv_apply e r, x_smul_cartanHom_smul, hq, ← mul_smul, ← map_mul,
      ← rankOne_equiv_apply e, e.symm_apply_apply, hq_eq, RingHom.id_apply,
      TorusTwistMod.x_smul_of, ACX.x_smul_ofPoly, ← map_smul, Polynomial.smul_eq_C_mul]
    congr 2; ring
  | hy =>
    set r : k[X] := e.symm m; have hmr : e r = m := e.apply_symm_apply m
    rw [← hmr, rankOne_equiv_apply e r, y_smul_cartanHom_smul, hp, ← mul_smul, ← map_mul,
      ← rankOne_equiv_apply e, e.symm_apply_apply, hp_eq, RingHom.id_apply,
      TorusTwistMod.y_smul_of, ACX.y_smul_ofPoly, ← map_smul, Polynomial.smul_eq_C_mul]
    congr 2; ring
  | hh => simpa only [RingHom.id_apply, cartanHom_X] using hcart Polynomial.X m
  | halg r => simpa only [RingHom.id_apply, cartanHom_C] using hcart (Polynomial.C r) m
  | hadd _ _ ha₁ ha₂ =>
    simp only [add_smul, map_add, TorusTwistMod.of_add, RingHom.id_apply] at ha₁ ha₂ ⊢
    rw [ha₁, ha₂]
  | hmul _ _ ha₁ ha₂ =>
    simp only [mul_smul, RingHom.id_apply] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]

private lemma torusTwistMod_acx_gen_actions {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (lam : kˣ) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    let b := TorusTwistMod.of lam (ACX.ofPoly hu hg C X hX 1)
    y k g • b = cartanHom k g (Polynomial.C ((lam⁻¹ : kˣ) : k) * acxP u C X) • b ∧
      x k g • b = cartanHom k g (Polynomial.C (lam : k) * acxQ X) • b := by
  refine ⟨?_, ?_⟩
  · rw [TorusTwistMod.y_smul_of, ACX.y_smul_ofPoly, Polynomial.one_comp, one_mul,
      TorusTwistMod.cartanHom_smul_of, ACX.cartanHom_smul_ofPoly, mul_one, ← map_smul,
      Polynomial.smul_eq_C_mul]
  · rw [TorusTwistMod.x_smul_of, ACX.x_smul_ofPoly, Polynomial.one_comp, one_mul,
      TorusTwistMod.cartanHom_smul_of, ACX.cartanHom_smul_ofPoly, mul_one, ← map_smul,
      Polynomial.smul_eq_C_mul]

/-- Distinct triples `(C, λ, X)` yield pairwise non-isomorphic modules $\mathsf{F}_\lambda A_C(X)$.
-/
theorem nonempty_linearEquiv_torusTwistMod_acx_iff {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (lam lam' : kˣ) (C C' : k) (X X' : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) (hX' : X' ≤ (u + Polynomial.C C').roots) :
    Nonempty (TorusTwistMod lam (ACX hu hg C X hX) ≃ₗ[SmithAlgebra k g]
      TorusTwistMod lam' (ACX hu hg C' X' hX')) ↔
      C = C' ∧ lam = lam' ∧ X = X' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hC, hlam, hXeq⟩ ↦ by subst hC hlam hXeq; exact ⟨LinearEquiv.refl _ _⟩⟩
  set b₁ := TorusTwistMod.of lam (ACX.ofPoly hu hg C X hX 1)
  have hC : C = C' := by
    have h1 : e (casimir k g u • b₁) = C • e b₁ := by
      rw [TorusTwistMod.casimir_smul_of, ACX.casimir_smul, ← TorusTwistMod.smul_base_of,
        ← smul_one_smul (SmithAlgebra k g) C b₁, map_smul, smul_one_smul]
    have h2 : e (casimir k g u • b₁) = C' • e b₁ := by
      rw [map_smul, ← TorusTwistMod.of_to (e b₁), TorusTwistMod.casimir_smul_of, ACX.casimir_smul,
        ← TorusTwistMod.smul_base_of, TorusTwistMod.of_to]
    have hne : e b₁ ≠ 0 := fun h0 ↦
      one_ne_zero (α := k[X]) (congrArg (fun v : TorusTwistMod lam (ACX hu hg C X hX) ↦
        ACX.toPoly hu hg C X hX v.to) (e.injective (h0.trans (map_zero e).symm)))
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self])).resolve_right
      hne)
  let _ : Module k[X] (ACX hu hg C X hX) :=
    Module.compHom (ACX hu hg C X hX) (cartanHom k g).toRingHom
  let _ : Module k[X] (ACX hu hg C' X' hX') :=
    Module.compHom (ACX hu hg C' X' hX') (cartanHom k g).toRingHom
  let _ : Module k[X] (TorusTwistMod lam (ACX hu hg C X hX)) :=
    Module.compHom (TorusTwistMod lam (ACX hu hg C X hX)) (cartanHom k g).toRingHom
  let _ : Module k[X] (TorusTwistMod lam' (ACX hu hg C' X' hX')) :=
    Module.compHom (TorusTwistMod lam' (ACX hu hg C' X' hX')) (cartanHom k g).toRingHom
  let e₁ : k[X] ≃ₗ[k[X]] TorusTwistMod lam' (ACX hu hg C' X' hX') :=
    ((ACX.cartanLinearEquiv hu hg C X hX).trans (TorusTwistMod.cartanLinearEquiv lam _)).trans
      (restrictCartanLinearEquiv e)
  let e₂ : k[X] ≃ₗ[k[X]] TorusTwistMod lam' (ACX hu hg C' X' hX') :=
    (ACX.cartanLinearEquiv hu hg C' X' hX').trans (TorusTwistMod.cartanLinearEquiv lam' _)
  have ha₁ := torusTwistMod_acx_gen_actions hu hg lam C X hX
  have ha₂ := torusTwistMod_acx_gen_actions hu hg lam' C' X' hX'
  have he1 : e₁ 1 = e b₁ := by
    simp only [e₁, LinearEquiv.trans_apply, restrictCartanLinearEquiv_apply]
    rfl
  have hp₁ : y k g • e₁ 1 =
      cartanHom k g (Polynomial.C ((lam⁻¹ : kˣ) : k) * acxP u C X) • e₁ 1 := by
    rw [he1, ← map_smul, ha₁.1, map_smul]
  have hq₁ : x k g • e₁ 1 = cartanHom k g (Polynomial.C (lam : k) * acxQ X) • e₁ 1 := by
    rw [he1, ← map_smul, ha₁.2, map_smul]
  have hq_eq : Polynomial.C (lam : k) * acxQ X = Polynomial.C (lam' : k) * acxQ X' :=
    (rankOne_action_poly_unique e₁ e₂ hp₁ ha₂.1 hq₁ ha₂.2).2
  have hlam : lam = lam' := Units.ext <| by
    have hlc := congrArg Polynomial.leadingCoeff hq_eq
    rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_C, (acxQ_monic X).leadingCoeff, (acxQ_monic X').leadingCoeff,
      mul_one, mul_one] at hlc
  have hX_eq : X = X' := by
    have hrt := congrArg Polynomial.roots hq_eq
    rwa [Polynomial.roots_C_mul _ lam.ne_zero, Polynomial.roots_C_mul _ lam'.ne_zero,
      roots_acxQ, roots_acxQ] at hrt
  exact ⟨hC, hlam, hX_eq⟩

/-- Index type of isomorphism classes in $\mathfrak{U}_1$: triples `(C, λ, X)` with
`X ≤ (u + C).roots`. -/
abbrev CategoryU1SkeletonIdx {k : Type u} [Field k] (u : k[X]) : Type u :=
  (C : k) × kˣ × { X : Multiset k // X ≤ (u + Polynomial.C C).roots }

section Skeleton

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0)

/-- Object assignment `⟨C, lam, ⟨X, hX⟩⟩ ↦ 𝔽_lam A_C(X)` into `CategoryU1 k g`. -/
@[expose] def categoryU1SkeletonObj (idx : CategoryU1SkeletonIdx u) : CategoryU1 k g :=
  ⟨ModuleCat.of (SmithAlgebra k g) (TorusTwistMod idx.2.1 (ACX hu hg idx.1 idx.2.2.1 idx.2.2.2)),
    isCartanFreeRankOne_torusTwistMod_acx hu hg idx.2.1 idx.1 idx.2.2.1 idx.2.2.2⟩
/-- The induced skeletal category on `CategoryU1SkeletonIdx u` representing $\mathfrak{U}_1$. -/
@[expose] def CategoryU1Skeleton : Type u :=
  CategoryTheory.InducedCategory (CategoryU1 k g) (categoryU1SkeletonObj hu hg)
/-- Category structure on `CategoryU1Skeleton hu hg`, induced from `CategoryU1 k g`. -/
instance instCategoryCategoryU1Skeleton : CategoryTheory.Category.{u} (CategoryU1Skeleton hu hg) :=
  inferInstanceAs (CategoryTheory.Category (CategoryTheory.InducedCategory (CategoryU1 k g) _))
/-- The canonical inclusion functor `CategoryU1Skeleton hu hg ⥤ CategoryU1 k g`. -/
@[expose] def categoryU1SkeletonFunctor : CategoryU1Skeleton hu hg ⥤ CategoryU1 k g :=
  CategoryTheory.inducedFunctor (categoryU1SkeletonObj hu hg)
@[simp, grind =] theorem categoryU1SkeletonFunctor_obj (idx : CategoryU1Skeleton hu hg) :
    (categoryU1SkeletonFunctor hu hg).obj idx = categoryU1SkeletonObj hu hg idx := rfl
/-- `categoryU1SkeletonFunctor` is full. -/
instance instFullCategoryU1SkeletonFunctor : (categoryU1SkeletonFunctor hu hg).Full :=
  CategoryTheory.InducedCategory.full (categoryU1SkeletonObj hu hg)
/-- `categoryU1SkeletonFunctor` is faithful. -/
instance instFaithfulCategoryU1SkeletonFunctor : (categoryU1SkeletonFunctor hu hg).Faithful :=
  CategoryTheory.InducedCategory.faithful (categoryU1SkeletonObj hu hg)
/-- `categoryU1SkeletonFunctor` is essentially surjective. -/
instance instEssSurjCategoryU1SkeletonFunctor : (categoryU1SkeletonFunctor hu hg).EssSurj where
  mem_essImage M := by
    obtain ⟨lam, C, X, hX, ⟨e⟩⟩ :=
      (isCartanFreeRankOne_iff_exists_torusTwistMod_acx hu hg M.obj).mp M.property
    exact ⟨⟨C, lam, ⟨X, hX⟩⟩, ⟨(isCartanFreeRankOne k g).isoMk e.symm.toModuleIso⟩⟩
/-- `categoryU1SkeletonFunctor` is an equivalence of categories. -/
instance instIsEquivalenceCategoryU1SkeletonFunctor :
    (categoryU1SkeletonFunctor hu hg).IsEquivalence where

/-- `CategoryU1Skeleton hu hg` is skeletal: isomorphic indices are equal. -/
theorem skeletal_categoryU1Skeleton : CategoryTheory.Skeletal (CategoryU1Skeleton hu hg) := by
  rintro ⟨C, lam, ⟨X, hX⟩⟩ ⟨C', lam', ⟨X', hX'⟩⟩ ⟨iso⟩
  have hmod :
      ModuleCat.of (SmithAlgebra k g) (TorusTwistMod lam (ACX hu hg C X hX)) ≅
        ModuleCat.of (SmithAlgebra k g) (TorusTwistMod lam' (ACX hu hg C' X' hX')) :=
    (isCartanFreeRankOne k g).ι.mapIso ((categoryU1SkeletonFunctor hu hg).mapIso iso)
  rcases (nonempty_linearEquiv_torusTwistMod_acx_iff hu hg lam lam' C C' X X' hX hX').mp
      ⟨hmod.toLinearEquiv⟩ with ⟨rfl, rfl, rfl⟩
  rfl

/-- The family `{𝔽_λ A_C(X) | C ∈ k, λ ∈ kˣ, X ≤ (u + C).roots}` forms a skeleton of the
category $\mathfrak{U}_1$. -/
theorem isSkeletonOf_categoryU1Skeleton :
    CategoryTheory.IsSkeletonOf (CategoryU1 k g) (CategoryU1Skeleton hu hg)
      (categoryU1SkeletonFunctor hu hg) where
  skel := skeletal_categoryU1Skeleton hu hg
  eqv := instIsEquivalenceCategoryU1SkeletonFunctor hu hg

end Skeleton

end ClassificationAndSkeleton

end Papers.arxiv_2308_07881
