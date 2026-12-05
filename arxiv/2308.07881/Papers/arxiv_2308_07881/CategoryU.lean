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

public import PaperLib.Algebra.Algebra.SmithAlgebra.Center
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The Categories $\mathfrak{U}$ and $\mathfrak{U}_1$ of Cartan-Free Smith Algebra Modules

Formalization of Section 3 and the first half of Section 3.1 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`): the categories $\mathfrak{U}$ and $\mathfrak{U}_1$ of
`SmithAlgebra k g`-modules free of finite rank (resp. rank one) over $k[h]$, their matrix
characterization and Casimir equations, and central characters on $\mathfrak{U}_1$.

## Main declarations

* `isCartanFreeFinite`, `CategoryU`, `isCartanFreeRankOne`, `CategoryU1`,
  `isCartanFreeRankOne_iff_nonempty_linearEquiv`, `restrictCartanLinearEquiv`: the categories
  $\mathfrak{U}$ and $\mathfrak{U}_1$.
* `y_smul_cartanHom_smul`, `x_smul_cartanHom_smul`, `IsSmithMatrixPair`, `CartanMatrixMod`,
  `isSmithMatrixPair_of_cartanAction`, `module_eq_of_cartanAction`, `cartanMatrixModEquivOfAction`:
  matrix characterization of objects of $\mathfrak{U}$.
* `HasCentralCharacter`, `centralCharOfCasimir`, `cartanMatrixMod_hasCentralCharacter_iff`,
  `matrix_Q_comp_mul_P_of_casimir`, `isSmithMatrixPair_of_casimir_eqs`,
  `cartanMatrixMod_hasCentralCharacter_of_casimir_eqs`: Casimir matrix equations.
* `rankOne_action_poly_unique`, `existsUnique_centralCharacter_of_rankOne`: central character
  existence and uniqueness on $\mathfrak{U}_1$.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`, Section 3 and Section 3.1):
* `\label{eq:comutation-with-x-and-y}`: `y_smul_cartanHom_smul`, `x_smul_cartanHom_smul`.
* `\label{def:p,q-1}`, `\label{eq:condition-p,q}`: `IsSmithMatrixPair`,
  `CartanMatrixMod`, `isSmithMatrixPair_of_cartanAction`, `module_eq_of_cartanAction`,
  `cartanMatrixModEquivOfAction`.
* `\label{u-cent-char-1}`, `\label{u-cent-char-2}` and converse: `HasCentralCharacter`,
  `cartanMatrixMod_hasCentralCharacter_iff`, `matrix_Q_comp_mul_P_of_casimir`,
  `isSmithMatrixPair_of_casimir_eqs`, `cartanMatrixMod_hasCentralCharacter_of_casimir_eqs`.
* `\label{lem:elements-in-U1-has-central-character}`: `rankOne_action_poly_unique`,
  `existsUnique_centralCharacter_of_rankOne`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial CategoryTheory Algebra
open PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

universe u

/-! ### 1. Cartan restriction and the categories $\mathfrak{U}$ and $\mathfrak{U}_1$ -/

section Categories

variable (k : Type u) [Field k] (g : k[X])

/-- Object property selecting `SmithAlgebra k g`-modules free and finite over `k[X]` via
`cartanHom k g`. -/
@[expose] def isCartanFreeFinite :
    CategoryTheory.ObjectProperty (ModuleCat.{u} (SmithAlgebra k g)) :=
  fun M ↦
    let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
    Module.Free k[X] M ∧ Module.Finite k[X] M
/-- Definitional characterization of `isCartanFreeFinite`. -/
theorem isCartanFreeFinite_def (M : ModuleCat.{u} (SmithAlgebra k g)) :
    isCartanFreeFinite k g M =
      (let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
      Module.Free k[X] M ∧ Module.Finite k[X] M) := rfl
@[simp, grind =] theorem isCartanFreeFinite_iff (M : ModuleCat.{u} (SmithAlgebra k g)) :
    isCartanFreeFinite k g M ↔
      let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
      Module.Free k[X] M ∧ Module.Finite k[X] M := Iff.rfl
/-- The category $\mathfrak{U}$ of `SmithAlgebra k g`-modules free of finite rank over `k[h]`. -/
abbrev CategoryU : Type (u + 1) := (isCartanFreeFinite k g).FullSubcategory

/-- Object property selecting `SmithAlgebra k g`-modules free of rank one over `k[X]` via
`cartanHom k g`. -/
@[expose] def isCartanFreeRankOne :
    CategoryTheory.ObjectProperty (ModuleCat.{u} (SmithAlgebra k g)) :=
  fun M ↦
    let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
    Module.Free k[X] M ∧ Module.Finite k[X] M ∧ Module.finrank k[X] M = 1
/-- Definitional characterization of `isCartanFreeRankOne`. -/
theorem isCartanFreeRankOne_def (M : ModuleCat.{u} (SmithAlgebra k g)) :
    isCartanFreeRankOne k g M =
      (let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
      Module.Free k[X] M ∧ Module.Finite k[X] M ∧ Module.finrank k[X] M = 1) := rfl
@[simp, grind =] theorem isCartanFreeRankOne_iff (M : ModuleCat.{u} (SmithAlgebra k g)) :
    isCartanFreeRankOne k g M ↔
      let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
      Module.Free k[X] M ∧ Module.Finite k[X] M ∧ Module.finrank k[X] M = 1 := Iff.rfl
/-- The category $\mathfrak{U}_1$ of `SmithAlgebra k g`-modules free of rank one over `k[h]`. -/
abbrev CategoryU1 : Type (u + 1) := (isCartanFreeRankOne k g).FullSubcategory

/-- Every rank-one Cartan-free module lies in `isCartanFreeFinite`. -/
theorem isCartanFreeRankOne_le_isCartanFreeFinite :
    isCartanFreeRankOne k g ≤ isCartanFreeFinite k g :=
  fun _ ⟨hfree, hfin, _⟩ ↦ ⟨hfree, hfin⟩

/-- A `SmithAlgebra k g`-module is free of rank one over `k[h]` iff it is `k[X]`-linearly
isomorphic to `k[X]` under `cartanHom k g`. -/
theorem isCartanFreeRankOne_iff_nonempty_linearEquiv (M : ModuleCat.{u} (SmithAlgebra k g)) :
    isCartanFreeRankOne k g M ↔
      let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
      Nonempty (k[X] ≃ₗ[k[X]] M) := by
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  refine ⟨fun ⟨_, _, hr⟩ ↦ Module.nonempty_linearEquiv_of_finrank_eq_one hr, fun ⟨e⟩ ↦ ?_⟩
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e,
    by rw [← e.finrank_eq]; exact CommSemiring.finrank_self k[X]⟩

end Categories

/-- Restricting a `SmithAlgebra k g`-linear equivalence along `cartanHom k g`. -/
@[expose] def restrictCartanLinearEquiv {k : Type*} [Field k] {g : k[X]} {M N : Type*}
    [AddCommGroup M] [Module (SmithAlgebra k g) M]
    [AddCommGroup N] [Module (SmithAlgebra k g) N] (e : M ≃ₗ[SmithAlgebra k g] N) :
    let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
    let _ : Module k[X] N := Module.compHom N (cartanHom k g).toRingHom
    M ≃ₗ[k[X]] N :=
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  let _ : Module k[X] N := Module.compHom N (cartanHom k g).toRingHom
  { e.toAddEquiv with map_smul' := fun f m ↦ e.map_smul (cartanHom k g f) m }

@[simp, grind =] theorem restrictCartanLinearEquiv_apply {k : Type*} [Field k] {g : k[X]}
    {M N : Type*} [AddCommGroup M] [Module (SmithAlgebra k g) M]
    [AddCommGroup N] [Module (SmithAlgebra k g) N] (e : M ≃ₗ[SmithAlgebra k g] N) (m : M) :
    restrictCartanLinearEquiv e m = e m := rfl

/-- `isCartanFreeRankOne` is preserved by `SmithAlgebra k g`-linear equivalences. -/
theorem isCartanFreeRankOne_of_linearEquiv {k : Type u} [Field k] {g : k[X]}
    {M N : ModuleCat.{u} (SmithAlgebra k g)} (e : M ≃ₗ[SmithAlgebra k g] N)
    (hM : isCartanFreeRankOne k g M) : isCartanFreeRankOne k g N := by
  rw [isCartanFreeRankOne_iff_nonempty_linearEquiv] at hM ⊢
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  let _ : Module k[X] N := Module.compHom N (cartanHom k g).toRingHom
  rcases hM with ⟨eM⟩; exact ⟨eM.trans (restrictCartanLinearEquiv e)⟩

/-! ### 2. Shift identities and matrix characterization of $\mathfrak{U}$ -/

section MatrixCharacterization

/-- Module shift identity `y • (f(h) • v) = f(h - 1) • (y • v)`. -/
theorem y_smul_cartanHom_smul {R : Type*} [CommRing R] {g : R[X]} {M : Type*}
    [AddCommGroup M] [Module (SmithAlgebra R g) M] (f : R[X]) (v : M) :
    y R g • (cartanHom R g f • v) = cartanHom R g (f.comp (Polynomial.X - 1)) • (y R g • v) := by
  rw [← mul_smul, y_mul_cartanHom, mul_smul]

/-- Module shift identity `x • (f(h) • v) = f(h + 1) • (x • v)`. -/
theorem x_smul_cartanHom_smul {R : Type*} [CommRing R] {g : R[X]} {M : Type*}
    [AddCommGroup M] [Module (SmithAlgebra R g) M] (f : R[X]) (v : M) :
    x R g • (cartanHom R g f • v) = cartanHom R g (f.comp (Polynomial.X + 1)) • (x R g • v) := by
  rw [← mul_smul, x_mul_cartanHom, mul_smul]

private lemma comp_X_add_one_comp_X_sub_one {R : Type*} [CommRing R] (f : R[X]) :
    (f.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = f := by
  rw [Polynomial.comp_assoc]; simp [Polynomial.add_comp]
private lemma comp_X_sub_one_comp_X_add_one {R : Type*} [CommRing R] (f : R[X]) :
    (f.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = f := by
  rw [Polynomial.comp_assoc]; simp [Polynomial.sub_comp]

/-- A pair of matrices `(P, Q)` over `k[X]` satisfies the Smith matrix equation for `g` if
`Q(X - 1) * P - P(X + 1) * Q = g • 1`. -/
@[expose] def IsSmithMatrixPair (k : Type*) [Field k] (g : k[X]) {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) k[X]) : Prop :=
  Q.map (Polynomial.comp · (Polynomial.X - 1)) * P -
    P.map (Polynomial.comp · (Polynomial.X + 1)) * Q = g • (1 : Matrix (Fin n) (Fin n) k[X])
/-- Definitional characterization of `IsSmithMatrixPair`. -/
theorem isSmithMatrixPair_def (k : Type*) [Field k] (g : k[X]) {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) k[X]) :
    IsSmithMatrixPair k g P Q =
      (Q.map (Polynomial.comp · (Polynomial.X - 1)) * P -
        P.map (Polynomial.comp · (Polynomial.X + 1)) * Q =
        g • (1 : Matrix (Fin n) (Fin n) k[X])) := rfl
@[simp, grind =] theorem isSmithMatrixPair_iff (k : Type*) [Field k] (g : k[X]) {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) k[X]) :
    IsSmithMatrixPair k g P Q ↔
      Q.map (Polynomial.comp · (Polynomial.X - 1)) * P -
        P.map (Polynomial.comp · (Polynomial.X + 1)) * Q =
        g • (1 : Matrix (Fin n) (Fin n) k[X]) := Iff.rfl

private def cartanMatrixHOp (k : Type*) [Field k] (n : ℕ) : Module.End k (Fin n → k[X]) where
  toFun v j := Polynomial.X * v j
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Polynomial.smul_eq_C_mul]; ring

private def cartanMatrixShiftOp {k : Type*} [Field k] {n : ℕ} (s : k[X])
    (A : Matrix (Fin n) (Fin n) k[X]) : Module.End k (Fin n → k[X]) where
  toFun v j := ∑ i : Fin n, (v i).comp s * A i j
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, Polynomial.add_comp, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp, mul_assoc, ← Finset.mul_sum]

private lemma cartanMatrixShiftOp_comp {k : Type*} [Field k] {n : ℕ} (s₁ s₂ : k[X])
    (hs : s₂.comp s₁ = Polynomial.X) (A B : Matrix (Fin n) (Fin n) k[X])
    (v : Fin n → k[X]) (l : Fin n) :
    cartanMatrixShiftOp s₁ A (cartanMatrixShiftOp s₂ B v) l =
      ∑ i : Fin n, v i * (B.map (Polynomial.comp · s₁) * A) i l := by
  have hsum : ∀ f : Fin n → k[X], (∑ i : Fin n, f i).comp s₁ = ∑ i : Fin n, (f i).comp s₁ :=
    fun f ↦ by simpa only [Polynomial.comp_eq_aeval] using map_sum (Polynomial.aeval s₁) f _
  have hcan : ∀ f : k[X], (f.comp s₂).comp s₁ = f := fun f ↦ by
    rw [Polynomial.comp_assoc, hs, Polynomial.comp_X]
  simp only [cartanMatrixShiftOp, LinearMap.coe_mk, AddHom.coe_mk, hsum, Polynomial.mul_comp,
    hcan, Finset.sum_mul, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma aeval_cartanMatrixHOp (k : Type*) [Field k] (n : ℕ) (f : k[X]) (v : Fin n → k[X]) :
    Polynomial.aeval (cartanMatrixHOp k n) f v = f • v := by
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, add_smul, hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp]
    have hpow : ∀ r : ℕ, (cartanMatrixHOp k n ^ r) v = (Polynomial.X ^ r) • v := fun r ↦ by
      induction r with
      | zero => exact (one_smul k[X] v).symm
      | succ r ihr =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, ihr]
        funext j; change Polynomial.X * (Polynomial.X ^ r * v j) = _
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hpow, Module.algebraMap_end_apply]
    funext j; simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul, smul_eq_mul, mul_assoc]

private lemma isSmithTriple_cartanMatrixOps {k : Type*} [Field k] {g : k[X]} {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) k[X]} (hPQ : IsSmithMatrixPair k g P Q) :
    IsSmithTriple k g (cartanMatrixShiftOp (Polynomial.X + 1) Q)
      (cartanMatrixShiftOp (Polynomial.X - 1) P) (cartanMatrixHOp k n) := by
  refine ⟨LinearMap.ext fun v ↦ funext fun j ↦ ?_, LinearMap.ext fun v ↦ funext fun j ↦ ?_,
    LinearMap.ext fun v ↦ funext fun l ↦ ?_⟩
  · simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, cartanMatrixHOp,
      cartanMatrixShiftOp, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.mul_comp, Polynomial.X_comp,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, Pi.sub_apply,
      Pi.neg_apply, cartanMatrixHOp, cartanMatrixShiftOp, LinearMap.coe_mk, AddHom.coe_mk,
      Polynomial.mul_comp, Polynomial.X_comp, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, aeval_cartanMatrixHOp,
      Pi.sub_apply, cartanMatrixShiftOp_comp _ _ (by simp [Polynomial.add_comp]),
      cartanMatrixShiftOp_comp _ _ (by simp [Polynomial.sub_comp]), ← Finset.sum_sub_distrib]
    simp only [← mul_sub, ← Matrix.sub_apply, (isSmithMatrixPair_iff ..).mp hPQ,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, mul_comm]

/-- The `SmithAlgebra k g`-module on `Fin n → k[X]` attached to a Smith matrix pair `(P, Q)`. -/
@[expose, nolint unusedArguments]
def CartanMatrixMod (k : Type*) [Field k] (g : k[X]) {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) k[X]) (_hPQ : IsSmithMatrixPair k g P Q) : Type _ :=
  Fin n → k[X]

namespace CartanMatrixMod

variable {k : Type*} [Field k] {g : k[X]} {n : ℕ}
  {P Q : Matrix (Fin n) (Fin n) k[X]} {hPQ : IsSmithMatrixPair k g P Q}

/-- Additive group structure on `CartanMatrixMod`, inherited from `Fin n → k[X]`. -/
instance instAddCommGroup : AddCommGroup (CartanMatrixMod k g P Q hPQ) :=
  inferInstanceAs (AddCommGroup (Fin n → k[X]))
/-- Base `k`-module structure on `CartanMatrixMod`, inherited from `Fin n → k[X]`. -/
instance instModuleBase : Module k (CartanMatrixMod k g P Q hPQ) :=
  inferInstanceAs (Module k (Fin n → k[X]))
/-- Algebra representation `SmithAlgebra k g →ₐ[k] Module.End k (Fin n → k[X])` for `(P, Q)`. -/
def actionHom (hPQ : IsSmithMatrixPair k g P Q) :
    SmithAlgebra k g →ₐ[k] Module.End k (Fin n → k[X]) :=
  liftAlgHom k g (cartanMatrixShiftOp (Polynomial.X + 1) Q)
    (cartanMatrixShiftOp (Polynomial.X - 1) P) (cartanMatrixHOp k n)
    (isSmithTriple_cartanMatrixOps hPQ)
/-- `SmithAlgebra k g`-module structure on `CartanMatrixMod`. -/
instance instModule : Module (SmithAlgebra k g) (CartanMatrixMod k g P Q hPQ) :=
  Module.compHom (Fin n → k[X]) (actionHom hPQ).toRingHom
/-- Canonical `k`-linear equivalence from `Fin n → k[X]` into `CartanMatrixMod k g P Q hPQ`. -/
@[expose] def ofVec (hPQ : IsSmithMatrixPair k g P Q) :
    (Fin n → k[X]) ≃ₗ[k] CartanMatrixMod k g P Q hPQ := LinearEquiv.refl k (Fin n → k[X])
/-- Canonical `k`-linear equivalence from `CartanMatrixMod k g P Q hPQ` to `Fin n → k[X]`. -/
@[expose] def toVec (hPQ : IsSmithMatrixPair k g P Q) :
    CartanMatrixMod k g P Q hPQ ≃ₗ[k] (Fin n → k[X]) := (ofVec hPQ).symm
/-- Scalar tower compatibility `k → SmithAlgebra k g → CartanMatrixMod`. -/
instance instIsScalarTower : IsScalarTower k (SmithAlgebra k g) (CartanMatrixMod k g P Q hPQ) where
  smul_assoc c a m := by
    change actionHom hPQ (c • a) (toVec hPQ m) = c • actionHom hPQ a (toVec hPQ m)
    rw [map_smul, LinearMap.smul_apply]

@[simp, grind =] theorem toVec_ofVec (v : Fin n → k[X]) : toVec hPQ (ofVec hPQ v) = v := rfl
@[simp, grind =] theorem ofVec_toVec (m : CartanMatrixMod k g P Q hPQ) :
    ofVec hPQ (toVec hPQ m) = m := rfl
@[simp, grind =] theorem actionHom_apply (a : SmithAlgebra k g) (w : Fin n → k[X]) :
    actionHom hPQ a w = toVec hPQ (a • ofVec hPQ w) := rfl
@[simp, grind =] theorem ofVec_symm : (ofVec hPQ).symm = toVec hPQ := rfl
@[simp, grind =] theorem toVec_symm : (toVec hPQ).symm = ofVec hPQ := rfl
@[ext] theorem ext {m₁ m₂ : CartanMatrixMod k g P Q hPQ} (h : toVec hPQ m₁ = toVec hPQ m₂) :
    m₁ = m₂ := (toVec hPQ).injective h

@[simp, grind =] theorem toVec_cartanHom_smul (f : k[X]) (m : CartanMatrixMod k g P Q hPQ) :
    toVec hPQ (cartanHom k g f • m) = f • toVec hPQ m := by
  change actionHom hPQ (Polynomial.aeval (h k g) f) (toVec hPQ m) = f • toVec hPQ m
  rw [← Polynomial.aeval_algHom_apply, actionHom, liftAlgHom_h, aeval_cartanMatrixHOp]
@[simp, grind =] theorem toVec_x_smul (m : CartanMatrixMod k g P Q hPQ) (j : Fin n) :
    toVec hPQ (x k g • m) j = ∑ i : Fin n, (toVec hPQ m i).comp (Polynomial.X + 1) * Q i j := by
  change actionHom hPQ (x k g) (toVec hPQ m) j = _; rw [actionHom, liftAlgHom_x]; rfl
@[simp, grind =] theorem toVec_y_smul (m : CartanMatrixMod k g P Q hPQ) (j : Fin n) :
    toVec hPQ (y k g • m) j = ∑ i : Fin n, (toVec hPQ m i).comp (Polynomial.X - 1) * P i j := by
  change actionHom hPQ (y k g) (toVec hPQ m) j = _; rw [actionHom, liftAlgHom_y]; rfl
@[simp, grind =] theorem cartanHom_smul_ofVec (f : k[X]) (v : Fin n → k[X]) :
    cartanHom k g f • ofVec hPQ v = ofVec hPQ (f • v) :=
  (toVec hPQ).injective (by rw [toVec_cartanHom_smul, toVec_ofVec, toVec_ofVec])
@[simp, grind =] theorem x_smul_ofVec (v : Fin n → k[X]) :
    x k g • ofVec hPQ v =
      ofVec hPQ (fun j ↦ ∑ i : Fin n, (v i).comp (Polynomial.X + 1) * Q i j) :=
  (toVec hPQ).injective (funext fun j ↦ by rw [toVec_x_smul, toVec_ofVec, toVec_ofVec])
@[simp, grind =] theorem y_smul_ofVec (v : Fin n → k[X]) :
    y k g • ofVec hPQ v =
      ofVec hPQ (fun j ↦ ∑ i : Fin n, (v i).comp (Polynomial.X - 1) * P i j) :=
  (toVec hPQ).injective (funext fun j ↦ by rw [toVec_y_smul, toVec_ofVec, toVec_ofVec])

private lemma sum_cartanHom_single (c : Fin n → k[X]) :
    ∑ j : Fin n, cartanHom k g (c j) • ofVec hPQ (Pi.single j (1 : k[X])) = ofVec hPQ c := by
  classical
  refine (toVec hPQ).injective (funext fun l ↦ ?_)
  rw [map_sum, Finset.sum_apply, toVec_ofVec]
  simp only [toVec_cartanHom_smul, toVec_ofVec, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_comp_single_mul (s : k[X]) (A : Matrix (Fin n) (Fin n) k[X]) (i l : Fin n) :
    ∑ r : Fin n, ((Pi.single i (1 : k[X]) : Fin n → k[X]) r).comp s * A r l = A i l := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Action of `y` on the `i`-th standard basis vector `ofVec hPQ (Pi.single i 1)`. -/
theorem y_smul_single (i : Fin n) :
    y k g • ofVec hPQ (Pi.single i (1 : k[X])) =
      ∑ j : Fin n, cartanHom k g (P i j) • ofVec hPQ (Pi.single j (1 : k[X])) := by
  rw [sum_cartanHom_single, y_smul_ofVec]; congr 1; funext l; exact sum_comp_single_mul _ P i l

/-- Action of `x` on the `i`-th standard basis vector `ofVec hPQ (Pi.single i 1)`. -/
theorem x_smul_single (i : Fin n) :
    x k g • ofVec hPQ (Pi.single i (1 : k[X])) =
      ∑ j : Fin n, cartanHom k g (Q i j) • ofVec hPQ (Pi.single j (1 : k[X])) := by
  rw [sum_cartanHom_single, x_smul_ofVec]; congr 1; funext l; exact sum_comp_single_mul _ Q i l

/-- `ofVec hPQ` as a `k[X]`-linear equivalence for the restricted Cartan action. -/
def cartanLinearEquiv (hPQ : IsSmithMatrixPair k g P Q) :
    let _ : Module k[X] (CartanMatrixMod k g P Q hPQ) :=
      Module.compHom (CartanMatrixMod k g P Q hPQ) (cartanHom k g).toRingHom
    (Fin n → k[X]) ≃ₗ[k[X]] CartanMatrixMod k g P Q hPQ :=
  let _ : Module k[X] (CartanMatrixMod k g P Q hPQ) :=
    Module.compHom (CartanMatrixMod k g P Q hPQ) (cartanHom k g).toRingHom
  { (ofVec hPQ).toAddEquiv with
    map_smul' := fun f v ↦ (cartanHom_smul_ofVec (hPQ := hPQ) f v).symm }

end CartanMatrixMod

/-- Every `CartanMatrixMod k g P Q hPQ` belongs to `isCartanFreeFinite k g`. -/
theorem CartanMatrixMod.isCartanFreeFinite {k : Type u} [Field k] {g : k[X]} {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) k[X]} (hPQ : IsSmithMatrixPair k g P Q) :
    Papers.arxiv_2308_07881.isCartanFreeFinite k g
      (ModuleCat.of (SmithAlgebra k g) (CartanMatrixMod k g P Q hPQ)) := by
  let _ : Module k[X] (CartanMatrixMod k g P Q hPQ) :=
    Module.compHom (CartanMatrixMod k g P Q hPQ) (cartanHom k g).toRingHom
  exact ⟨Module.Free.of_equiv (CartanMatrixMod.cartanLinearEquiv hPQ),
    Module.Finite.equiv (CartanMatrixMod.cartanLinearEquiv hPQ)⟩

section Converse

variable {k : Type*} [Field k] {g : k[X]} {n : ℕ}

private lemma pi_eq_sum_cartanHom_single [Module (SmithAlgebra k g) (Fin n → k[X])]
    (hcartan : ∀ (f : k[X]) (v : Fin n → k[X]), cartanHom k g f • v = f • v) (v : Fin n → k[X]) :
    v = ∑ i : Fin n, cartanHom k g (v i) • (Pi.single i (1 : k[X]) : Fin n → k[X]) := by
  classical
  funext j
  simp only [hcartan, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Action formula for `y` on any `SmithAlgebra k g`-module on `Fin n → k[X]` extending `k[X]`. -/
theorem y_smul_eq_of_cartanAction [Module (SmithAlgebra k g) (Fin n → k[X])]
    (hcartan : ∀ (f : k[X]) (v : Fin n → k[X]), cartanHom k g f • v = f • v)
    (v : Fin n → k[X]) (l : Fin n) :
    (y k g • v) l = ∑ i : Fin n, (v i).comp (Polynomial.X - 1) *
        (y k g • (Pi.single i (1 : k[X]) : Fin n → k[X])) l := by
  conv_lhs => rw [pi_eq_sum_cartanHom_single hcartan v]
  rw [Finset.smul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [y_smul_cartanHom_smul, hcartan, Pi.smul_apply, smul_eq_mul]

/-- Action formula for `x` on any `SmithAlgebra k g`-module on `Fin n → k[X]` extending `k[X]`. -/
theorem x_smul_eq_of_cartanAction [Module (SmithAlgebra k g) (Fin n → k[X])]
    (hcartan : ∀ (f : k[X]) (v : Fin n → k[X]), cartanHom k g f • v = f • v)
    (v : Fin n → k[X]) (l : Fin n) :
    (x k g • v) l = ∑ i : Fin n, (v i).comp (Polynomial.X + 1) *
        (x k g • (Pi.single i (1 : k[X]) : Fin n → k[X])) l := by
  conv_lhs => rw [pi_eq_sum_cartanHom_single hcartan v]
  rw [Finset.smul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [x_smul_cartanHom_smul, hcartan, Pi.smul_apply, smul_eq_mul]

/-- Converse to `CartanMatrixMod`: any `SmithAlgebra k g`-module on `Fin n → k[X]` extending the
coordinatewise `k[X]`-action determines a Smith matrix pair `(P, Q)`. -/
theorem isSmithMatrixPair_of_cartanAction [Module (SmithAlgebra k g) (Fin n → k[X])]
    (hcartan : ∀ (f : k[X]) (v : Fin n → k[X]), cartanHom k g f • v = f • v) :
    IsSmithMatrixPair k g
      (Matrix.of fun i j ↦ (y k g • (Pi.single i (1 : k[X]) : Fin n → k[X])) j)
      (Matrix.of fun i j ↦ (x k g • (Pi.single i (1 : k[X]) : Fin n → k[X])) j) := by
  classical
  rw [isSmithMatrixPair_iff]; refine Matrix.ext fun i l ↦ ?_
  have hrel : (y k g * x k g - x k g * y k g) • (Pi.single i (1 : k[X]) : Fin n → k[X]) =
      cartanHom k g g • (Pi.single i (1 : k[X]) : Fin n → k[X]) := by
    rw [y_mul_x_sub_x_mul_y, cartanHom_def]
  have hev := congrArg (fun v : Fin n → k[X] ↦ v l) hrel
  rw [sub_smul, mul_smul, mul_smul, Pi.sub_apply, hcartan, Pi.smul_apply, smul_eq_mul,
    y_smul_eq_of_cartanAction hcartan, x_smul_eq_of_cartanAction hcartan] at hev
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    eq_comm (a := i)] using hev

/-- Uniqueness of the `SmithAlgebra k g`-module structure on `Fin n → k[X]` extending the
coordinatewise `k[X]`-action from its action matrices `(P, Q)`. -/
theorem module_eq_of_cartanAction (m₁ m₂ : Module (SmithAlgebra k g) (Fin n → k[X]))
    (h₁ : ∀ (f : k[X]) (v : Fin n → k[X]), @SMul.smul _ _ m₁.toSMul (cartanHom k g f) v = f • v)
    (h₂ : ∀ (f : k[X]) (v : Fin n → k[X]), @SMul.smul _ _ m₂.toSMul (cartanHom k g f) v = f • v)
    (hy : ∀ i : Fin n,
      @SMul.smul _ _ m₁.toSMul (y k g) (Pi.single i (1 : k[X]) : Fin n → k[X]) =
      @SMul.smul _ _ m₂.toSMul (y k g) (Pi.single i (1 : k[X]) : Fin n → k[X]))
    (hx : ∀ i : Fin n,
      @SMul.smul _ _ m₁.toSMul (x k g) (Pi.single i (1 : k[X]) : Fin n → k[X]) =
      @SMul.smul _ _ m₂.toSMul (x k g) (Pi.single i (1 : k[X]) : Fin n → k[X])) : m₁ = m₂ := by
  refine Module.ext' m₁ m₂ fun a v ↦ ?_
  induction a using induction_generators k g generalizing v with
  | hx =>
    funext l
    rw [@x_smul_eq_of_cartanAction k _ g n m₁ h₁ v l, @x_smul_eq_of_cartanAction k _ g n m₂ h₂ v l]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun w : Fin n → k[X] ↦ (v i).comp (Polynomial.X + 1) * w l) (hx i)
  | hy =>
    funext l
    rw [@y_smul_eq_of_cartanAction k _ g n m₁ h₁ v l, @y_smul_eq_of_cartanAction k _ g n m₂ h₂ v l]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun w : Fin n → k[X] ↦ (v i).comp (Polynomial.X - 1) * w l) (hy i)
  | hh => rw [← cartanHom_X (R := k) (g := g)]; exact (h₁ _ v).trans (h₂ _ v).symm
  | halg _ => rw [← cartanHom_C (R := k) (g := g)]; exact (h₁ _ v).trans (h₂ _ v).symm
  | hadd a b ha hb => rw [m₁.add_smul a b v, m₂.add_smul a b v, ha, hb]
  | hmul a b ha hb => rw [m₁.mul_smul a b v, m₂.mul_smul a b v, hb, ha]

/-- Canonical `SmithAlgebra k g`-linear equivalence identifying any `SmithAlgebra k g`-module on
`Fin n → k[X]` extending the coordinatewise `k[X]`-action with `CartanMatrixMod`. -/
def cartanMatrixModEquivOfAction [Module (SmithAlgebra k g) (Fin n → k[X])]
    (hcartan : ∀ (f : k[X]) (v : Fin n → k[X]), cartanHom k g f • v = f • v) :
    (Fin n → k[X]) ≃ₗ[SmithAlgebra k g]
      CartanMatrixMod k g
        (Matrix.of fun i j ↦ (y k g • (Pi.single i (1 : k[X]) : Fin n → k[X])) j)
        (Matrix.of fun i j ↦ (x k g • (Pi.single i (1 : k[X]) : Fin n → k[X])) j)
        (isSmithMatrixPair_of_cartanAction hcartan) :=
  let hPQ := isSmithMatrixPair_of_cartanAction hcartan
  { (CartanMatrixMod.ofVec hPQ).toAddEquiv with
    map_smul' := fun a v ↦ by
      change CartanMatrixMod.ofVec hPQ (a • v) = a • CartanMatrixMod.ofVec hPQ v
      induction a using induction_generators k g generalizing v with
      | hx =>
        apply (CartanMatrixMod.toVec hPQ).injective; funext l
        simpa only [CartanMatrixMod.toVec_ofVec, CartanMatrixMod.toVec_x_smul, Matrix.of_apply]
          using x_smul_eq_of_cartanAction hcartan v l
      | hy =>
        apply (CartanMatrixMod.toVec hPQ).injective; funext l
        simpa only [CartanMatrixMod.toVec_ofVec, CartanMatrixMod.toVec_y_smul, Matrix.of_apply]
          using y_smul_eq_of_cartanAction hcartan v l
      | hh => rw [← cartanHom_X (R := k) (g := g), hcartan, CartanMatrixMod.cartanHom_smul_ofVec]
      | halg _ =>
        rw [← cartanHom_C (R := k) (g := g), hcartan, CartanMatrixMod.cartanHom_smul_ofVec]
      | hadd _ _ ha hb => rw [add_smul, add_smul, map_add, ha, hb]
      | hmul _ _ ha hb => rw [mul_smul, mul_smul, ha, hb] }

end Converse

end MatrixCharacterization

/-! ### 3. Central characters and Casimir matrix equations -/

section CentralCharacter

/-- A `SmithAlgebra k g`-module `M` has central character `χ` if every central element `z` acts on
`M` by scalar multiplication by `χ z`. -/
@[expose, nolint unusedArguments]
def HasCentralCharacter (k : Type*) [Field k] {g : k[X]} (M : Type*)
    [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M]
    (χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k) : Prop :=
  ∀ z : Subalgebra.center k (SmithAlgebra k g), ∀ m : M, (z : SmithAlgebra k g) • m = χ z • m

/-- Definitional characterization of `HasCentralCharacter`. -/
theorem hasCentralCharacter_def (k : Type*) [Field k] {g : k[X]} (M : Type*)
    [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M]
    (χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k) :
    HasCentralCharacter k M χ =
      (∀ z : Subalgebra.center k (SmithAlgebra k g), ∀ m : M,
        (z : SmithAlgebra k g) • m = χ z • m) := rfl

@[simp, grind =]
theorem hasCentralCharacter_iff (k : Type*) [Field k] {g : k[X]} (M : Type*)
    [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M]
    (χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k) :
    HasCentralCharacter k M χ ↔
      ∀ z : Subalgebra.center k (SmithAlgebra k g), ∀ m : M,
        (z : SmithAlgebra k g) • m = χ z • m := Iff.rfl

/-- On a nontrivial module, the central character is unique if it exists. -/
theorem HasCentralCharacter.unique {k : Type*} [Field k] {g : k[X]} {M : Type*}
    [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M] [Nontrivial M]
    {χ₁ χ₂ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k}
    (h₁ : HasCentralCharacter k M χ₁) (h₂ : HasCentralCharacter k M χ₂) : χ₁ = χ₂ := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M); ext z
  have h0 : (χ₁ z - χ₂ z) • m = 0 := by rw [sub_smul, ← h₁ z m, ← h₂ z m, sub_self]
  by_contra hne
  exact hm (by
    rw [← one_smul k m, ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_smul, h0, smul_zero])

/-- Over a characteristic-zero field, the `k`-algebra character on `Subalgebra.center` sending
`casimir k g u` to `C`. -/
@[expose]
def centralCharOfCasimir (k : Type*) [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (C : k) : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k :=
  (Polynomial.aeval C).comp (casimirCenterEquiv k hu).symm.toAlgHom

/-- Definitional characterization of `centralCharOfCasimir`. -/
theorem centralCharOfCasimir_def (k : Type*) [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (C : k) :
    centralCharOfCasimir k hu C =
      (Polynomial.aeval C).comp (casimirCenterEquiv k hu).symm.toAlgHom := rfl

@[simp, grind =]
theorem centralCharOfCasimir_casimir (k : Type*) [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (C : k) :
    centralCharOfCasimir k hu C ⟨casimir k g u, casimir_mem_center hu⟩ = C := by
  rw [centralCharOfCasimir_def, AlgHom.comp_apply]
  change Polynomial.aeval C ((casimirCenterEquiv k hu).symm ⟨casimir k g u, casimir_mem_center hu⟩)
    = C
  rw [casimirCenterEquiv_symm_casimir, Polynomial.aeval_X]

private lemma toVec_casimir_smul_cartanMatrixMod {k : Type*} [Field k] {g u : k[X]} {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) k[X]} (hPQ : IsSmithMatrixPair k g P Q)
    (m : CartanMatrixMod k g P Q hPQ) (l : Fin n) :
    CartanMatrixMod.toVec hPQ (casimir k g u • m) l =
      (∑ i : Fin n, CartanMatrixMod.toVec hPQ m i *
        (P.map (Polynomial.comp · (Polynomial.X + 1)) * Q) i l) -
        u * CartanMatrixMod.toVec hPQ m l := by
  rw [casimir_def, sub_smul, mul_smul, map_sub, Pi.sub_apply, CartanMatrixMod.toVec_cartanHom_smul,
    Pi.smul_apply, smul_eq_mul, CartanMatrixMod.toVec_x_smul]
  congr 1
  have hy : CartanMatrixMod.toVec hPQ (y k g • m) =
      cartanMatrixShiftOp (Polynomial.X - 1) P (CartanMatrixMod.toVec hPQ m) :=
    funext fun j ↦ CartanMatrixMod.toVec_y_smul m j
  rw [hy]; exact cartanMatrixShiftOp_comp _ _ (by simp [Polynomial.sub_comp]) Q P _ l

section CharZeroCasimir

variable {k : Type*} [Field k] [CharZero k] {g u : k[X]} (hu : delta k u = g)

/-- Over a characteristic-zero field, `HasCentralCharacter k M χ` holds iff `casimir k g u` acts by
the scalar `χ ⟨casimir k g u, casimir_mem_center hu⟩`. -/
theorem hasCentralCharacter_iff_casimir_smul {M : Type*} [AddCommGroup M] [Module k M]
    [Module (SmithAlgebra k g) M] [IsScalarTower k (SmithAlgebra k g) M]
    (χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k) :
    HasCentralCharacter k M χ ↔
      ∀ m : M, casimir k g u • m = χ ⟨casimir k g u, casimir_mem_center hu⟩ • m := by
  refine ⟨fun hχ m ↦ hχ ⟨casimir k g u, casimir_mem_center hu⟩ m, fun hcas z m ↦ ?_⟩
  set p : k[X] := (casimirCenterEquiv k hu).symm z
  have hz : z = casimirCenterEquiv k hu p := (AlgEquiv.apply_symm_apply _ z).symm
  have hz_val : (z : SmithAlgebra k g) = Polynomial.aeval (casimir k g u) p := by
    rw [hz, casimirCenterEquiv_apply]
  have hχz : χ z = Polynomial.aeval (χ ⟨casimir k g u, casimir_mem_center hu⟩) p := by
    rw [hz]
    change χ ((casimirCenterEquiv k hu : k[X] →ₐ[k] Subalgebra.center k (SmithAlgebra k g)) p) = _
    rw [casimirCenterEquiv_def, Polynomial.aeval_algHom_apply]
  rw [hz_val, hχz]
  induction p using Polynomial.induction_on' with
  | add _ _ hp₁ hp₂ => simp only [map_add, add_smul, hp₁, hp₂]
  | monomial r a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [mul_smul, Algebra.algebraMap_eq_smul_one, smul_one_smul, Algebra.algebraMap_self,
      RingHom.id_apply, mul_smul]; congr 1
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', pow_succ', mul_smul, mul_smul, ihr, smul_comm, hcas, smul_smul, smul_smul,
        mul_comm]

/-- Over a characteristic-zero field, `M` admits a central character sending `casimir k g u ↦ C`
iff `casimir k g u` acts by scalar multiplication by `C`. -/
theorem exists_hasCentralCharacter_casimir_iff {M : Type*} [AddCommGroup M] [Module k M]
    [Module (SmithAlgebra k g) M] [IsScalarTower k (SmithAlgebra k g) M] (C : k) :
    (∃ χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k,
      HasCentralCharacter k M χ ∧ χ ⟨casimir k g u, casimir_mem_center hu⟩ = C) ↔
      ∀ m : M, casimir k g u • m = C • m := by
  refine ⟨fun ⟨χ, hχ, hC⟩ m ↦ ?_,
    fun hcas ↦ ⟨centralCharOfCasimir k hu C, ?_, centralCharOfCasimir_casimir k hu C⟩⟩
  · rw [← hC]; exact (hasCentralCharacter_iff_casimir_smul hu χ).mp hχ m
  · rw [hasCentralCharacter_iff_casimir_smul hu, centralCharOfCasimir_casimir]; exact hcas

/-- Matrix characterization of central characters on `CartanMatrixMod`: `CartanMatrixMod k g P Q`
admits a central character sending `casimir k g u ↦ C` iff `P(X + 1) * Q = (u + C) • 1`. -/
theorem cartanMatrixMod_hasCentralCharacter_iff {n : ℕ} {P Q : Matrix (Fin n) (Fin n) k[X]}
    (hPQ : IsSmithMatrixPair k g P Q) (C : k) :
    (∃ χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k,
      HasCentralCharacter k (CartanMatrixMod k g P Q hPQ) χ ∧
        χ ⟨casimir k g u, casimir_mem_center hu⟩ = C) ↔
      P.map (Polynomial.comp · (Polynomial.X + 1)) * Q =
        (u + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X]) := by
  classical
  rw [exists_hasCentralCharacter_casimir_iff hu]
  constructor
  · intro hcas; refine Matrix.ext fun i l ↦ ?_
    have hev := congrArg (fun m ↦ CartanMatrixMod.toVec hPQ m l)
      (hcas (CartanMatrixMod.ofVec hPQ (Pi.single i (1 : k[X]))))
    rw [toVec_casimir_smul_cartanMatrixMod, map_smul, CartanMatrixMod.toVec_ofVec, Pi.smul_apply,
      Polynomial.smul_eq_C_mul] at hev
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hev
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hil : i = l
    · subst hil; simp only [↓reduceIte, mul_one] at hev ⊢
      exact eq_add_of_sub_eq' (by simpa only [add_comm] using hev)
    · have hli : l ≠ i := Ne.symm hil
      simp only [hli, hil, ↓reduceIte, mul_zero, sub_zero] at hev ⊢; exact hev
  · intro hmat m
    apply (CartanMatrixMod.toVec hPQ).injective; funext l
    rw [toVec_casimir_smul_cartanMatrixMod, hmat, map_smul, Pi.smul_apply,
      Polynomial.smul_eq_C_mul]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

end CharZeroCasimir

/-- From the Smith matrix equation and `P(X + 1) * Q = (u + C) • 1`, the reversed product satisfies
`Q(X - 1) * P = (u(X - 1) + C) • 1`. -/
theorem matrix_Q_comp_mul_P_of_casimir {k : Type*} [Field k] {g u : k[X]} (hu : delta k u = g)
    {n : ℕ} {P Q : Matrix (Fin n) (Fin n) k[X]} (hPQ : IsSmithMatrixPair k g P Q) (C : k)
    (h1 : P.map (Polynomial.comp · (Polynomial.X + 1)) * Q =
      (u + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X])) :
    Q.map (Polynomial.comp · (Polynomial.X - 1)) * P =
      (u.comp (Polynomial.X - 1) + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X]) := by
  have hsub := (isSmithMatrixPair_iff k g P Q).mp hPQ
  rw [h1, ← hu, delta_apply] at hsub
  rw [eq_add_of_sub_eq hsub, ← add_smul]; congr 1; abel

/-- Converse to the Casimir matrix equations: if `P(X + 1) * Q = (u + C) • 1` and
`Q(X - 1) * P = (u(X - 1) + C) • 1`, then `(P, Q)` is a Smith matrix pair for `g = delta k u`. -/
theorem isSmithMatrixPair_of_casimir_eqs {k : Type*} [Field k] {g u : k[X]} (hu : delta k u = g)
    {n : ℕ} {P Q : Matrix (Fin n) (Fin n) k[X]} (C : k)
    (h1 : P.map (Polynomial.comp · (Polynomial.X + 1)) * Q =
      (u + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X]))
    (h2 : Q.map (Polynomial.comp · (Polynomial.X - 1)) * P =
      (u.comp (Polynomial.X - 1) + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X])) :
    IsSmithMatrixPair k g P Q := by
  rw [isSmithMatrixPair_iff, h1, h2, ← sub_smul, ← hu, delta_apply]; congr 1; abel

/-- Converse central character statement: under the two Casimir matrix equations, the resulting
`CartanMatrixMod` carries the central character `centralCharOfCasimir k hu C`. -/
theorem cartanMatrixMod_hasCentralCharacter_of_casimir_eqs {k : Type*} [Field k] [CharZero k]
    {g u : k[X]} (hu : delta k u = g) {n : ℕ} {P Q : Matrix (Fin n) (Fin n) k[X]} (C : k)
    (h1 : P.map (Polynomial.comp · (Polynomial.X + 1)) * Q =
      (u + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X]))
    (h2 : Q.map (Polynomial.comp · (Polynomial.X - 1)) * P =
      (u.comp (Polynomial.X - 1) + Polynomial.C C) • (1 : Matrix (Fin n) (Fin n) k[X])) :
    HasCentralCharacter k
      (CartanMatrixMod k g P Q (isSmithMatrixPair_of_casimir_eqs hu C h1 h2))
      (centralCharOfCasimir k hu C) := by
  have hcas := (exists_hasCentralCharacter_casimir_iff hu C).mp
    ((cartanMatrixMod_hasCentralCharacter_iff hu
      (isSmithMatrixPair_of_casimir_eqs hu C h1 h2) C).mpr h1)
  rw [hasCentralCharacter_iff_casimir_smul hu, centralCharOfCasimir_casimir]; exact hcas

end CentralCharacter

/-! ### 4. Central characters on $\mathfrak{U}_1$ -/

section RankOneCentralCharacter

private lemma rankOne_equiv_apply {k : Type*} [Field k] {g : k[X]} {M : Type*}
    [AddCommGroup M] [Module (SmithAlgebra k g) M]
    (e : let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom; k[X] ≃ₗ[k[X]] M)
    (r : k[X]) : e r = cartanHom k g r • e 1 := by
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  have h : e (r • (1 : k[X])) = cartanHom k g r • e 1 := e.map_smul r 1
  simpa only [smul_eq_mul, mul_one] using h

/-- On a rank-one `k[h]`-free `SmithAlgebra k g`-module, the polynomials `p, q : k[X]` encoding
`y • b = p(h) • b` and `x • b = q(h) • b` are independent of the choice of `k[X]`-basis `e`. -/
theorem rankOne_action_poly_unique {k : Type*} [Field k] {g : k[X]} {M : Type*}
    [AddCommGroup M] [Module (SmithAlgebra k g) M]
    (e₁ e₂ : let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom; k[X] ≃ₗ[k[X]] M)
    {p₁ p₂ q₁ q₂ : k[X]}
    (hp₁ : y k g • e₁ 1 = cartanHom k g p₁ • e₁ 1) (hp₂ : y k g • e₂ 1 = cartanHom k g p₂ • e₂ 1)
    (hq₁ : x k g • e₁ 1 = cartanHom k g q₁ • e₁ 1) (hq₂ : x k g • e₂ 1 = cartanHom k g q₂ • e₂ 1) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom
  have hunit : IsUnit (e₁.symm (e₂ 1)) :=
    isUnit_iff_exists_inv.mpr ⟨e₂.symm (e₁ 1), e₂.injective <| by
      rw [rankOne_equiv_apply e₂, map_mul, mul_smul, ← rankOne_equiv_apply e₂,
        LinearEquiv.apply_symm_apply, ← rankOne_equiv_apply e₁, LinearEquiv.apply_symm_apply]⟩
  rcases Polynomial.isUnit_iff.mp hunit with ⟨c, _, hce⟩
  have hbc : e₂ 1 = cartanHom k g (Polynomial.C c) • e₁ 1 := by
    rw [hce, ← rankOne_equiv_apply e₁, LinearEquiv.apply_symm_apply]
  refine ⟨e₂.injective ?_, e₂.injective ?_⟩
  · rw [rankOne_equiv_apply e₂ p₁, rankOne_equiv_apply e₂ p₂, ← hp₂, hbc, y_smul_cartanHom_smul,
      Polynomial.C_comp, hp₁, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]
  · rw [rankOne_equiv_apply e₂ q₁, rankOne_equiv_apply e₂ q₂, ← hq₂, hbc, x_smul_cartanHom_smul,
      Polynomial.C_comp, hq₁, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]

/-- Every rank-one `k[h]`-free `SmithAlgebra k g`-module over a characteristic-zero field admits a
unique central character `χ`, satisfying `C (χ ⟨casimir k g u, _⟩) = p(X + 1) * q - u`. -/
theorem existsUnique_centralCharacter_of_rankOne {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) {M : Type*} [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M]
    (e : let _ : Module k[X] M := Module.compHom M (cartanHom k g).toRingHom; k[X] ≃ₗ[k[X]] M)
    {p q : k[X]} (hp : y k g • e 1 = cartanHom k g p • e 1)
    (hq : x k g • e 1 = cartanHom k g q • e 1) :
    (∃! χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k, HasCentralCharacter k M χ) ∧
      ∀ χ : Subalgebra.center k (SmithAlgebra k g) →ₐ[k] k, HasCentralCharacter k M χ →
        Polynomial.C (χ ⟨casimir k g u, casimir_mem_center hu⟩) =
          p.comp (Polynomial.X + 1) * q - u := by
  have hrel : q.comp (Polynomial.X - 1) * p - p.comp (Polynomial.X + 1) * q = g := by
    apply e.injective
    rw [rankOne_equiv_apply e g,
      rankOne_equiv_apply e (q.comp (Polynomial.X - 1) * p - p.comp (Polynomial.X + 1) * q),
      map_sub, _root_.sub_smul (R := SmithAlgebra k g), map_mul, map_mul, mul_smul, mul_smul, ← hp,
      ← hq, ← y_smul_cartanHom_smul, ← x_smul_cartanHom_smul, ← hq, ← hp, ← mul_smul, ← mul_smul,
      ← _root_.sub_smul (R := SmithAlgebra k g), y_mul_x_sub_x_mul_y]; rfl
  have hdelta : delta k (p.comp (Polynomial.X + 1) * q) = delta k u := by
    rw [hu, delta_apply, Polynomial.mul_comp, comp_X_add_one_comp_X_sub_one, mul_comm p]; exact hrel
  obtain ⟨C, hC⟩ := (delta_eq_delta_iff k (p.comp (Polynomial.X + 1) * q) u).mp hdelta
  have hcas_b : casimir k g u • e 1 = C • e 1 := by
    rw [casimir_def, _root_.sub_smul (R := SmithAlgebra k g), mul_smul, hp, x_smul_cartanHom_smul,
      hq, ← mul_smul, ← map_mul, ← _root_.sub_smul (R := SmithAlgebra k g),
      ← map_sub (cartanHom k g), hC, cartanHom_C, Algebra.algebraMap_eq_smul_one, smul_one_smul]
  have hcas : ∀ m : M, casimir k g u • m = C • m := fun m ↦ by
    have hm : m = cartanHom k g (e.symm m) • e 1 := by
      rw [← rankOne_equiv_apply e, LinearEquiv.apply_symm_apply]
    conv_lhs => rw [hm]
    rw [← mul_smul, (commute_casimir hu _).eq, mul_smul, hcas_b,
      ← smul_one_smul (SmithAlgebra k g) C (e 1), ← mul_smul,
      ← Algebra.algebraMap_eq_smul_one, (Algebra.commutes C _).symm, mul_smul,
      Algebra.algebraMap_eq_smul_one, smul_one_smul, ← hm]
  have hchar : HasCentralCharacter k M (centralCharOfCasimir k hu C) := by
    rw [hasCentralCharacter_iff_casimir_smul hu, centralCharOfCasimir_casimir]; exact hcas
  have _ : Nontrivial M := ⟨⟨e 0, e 1, fun h01 ↦ zero_ne_one (e.injective h01)⟩⟩
  have huniq : ∀ χ', HasCentralCharacter k M χ' → χ' = centralCharOfCasimir k hu C :=
    fun χ' hχ' ↦ HasCentralCharacter.unique (M := M) hχ' hchar
  exact ⟨⟨centralCharOfCasimir k hu C, hchar, huniq⟩,
    fun χ' hχ' ↦ by rw [huniq χ' hχ', centralCharOfCasimir_casimir, hC]⟩

end RankOneCentralCharacter

end Papers.arxiv_2308_07881
