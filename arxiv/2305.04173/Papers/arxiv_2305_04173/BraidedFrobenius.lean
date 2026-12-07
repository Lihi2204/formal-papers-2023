module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v5, https://arxiv.org/abs/2305.04173v5.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04173.BraidedAlgebra
public import Papers.arxiv_2305_04173.CoalgebraHelpers
public import Papers.arxiv_2305_04173.HopfBraidedAlgebra
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
public import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra

import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Braided Frobenius Algebras from Commutative Cocommutative Hopf Algebras

This module formalizes the Hopf heap braided algebra construction on `X ⊗[k] X` for a commutative
and cocommutative Hopf algebra `X` equipped with a cointegral (`TauCeti.IsLeftCointegral` /
`TauCeti.IsRightCointegral`, Section 2.4 of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology*, `arXiv:2305.04173v5`), under standard Lean axioms:

1. **Hopf heap ternary operation and Yang–Baxter operator**: `hopfHeapTernary`, `hopfHeapYB`,
   `hopfHeapYBInv`, Sweedler formula `hopfHeapYB_tmul_repr`, two-sided invertibility
   (`hopfHeapYB_comp_inv`, `hopfHeapYBInv_comp`), and the Yang–Baxter equation
   `isYangBaxter_hopfHeapYB`.
2. **Cup pairing, multiplication, and braided algebra**: `hopfHeapCup`, `hopfHeapMul`,
   associativity `isAssociativeMul_hopfHeapMul`, `YI` and `IY` compatibility (`isYICond_hopfHeap`,
   `isIYCond_hopfHeap`), the bundled `hopfHeapBraidedAlgebra` stated on canonical
   `TauCeti.IsLeftCointegral` and `TauCeti.IsRightCointegral`, and the non-degeneracy witness
   `exists_nontrivial_hopfHeapBraidedAlgebra` on `MonoidAlgebra k (Multiplicative ℤ)` using
   `TauCeti.isLeftCointegral_monoidAlgebra_coord_one` and
   `TauCeti.isRightCointegral_monoidAlgebra_coord_one`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 2.4 (lines 469–505):
  - Cointegrals (`\lambda : X \to k`): `TauCeti.IsLeftCointegral`, `TauCeti.IsRightCointegral`,
    `TauCeti.isLeftCointegral_iff_isRightCointegral`,
    `TauCeti.isLeftCointegral_monoidAlgebra_coord_one`,
    `TauCeti.isRightCointegral_monoidAlgebra_coord_one`
  - Heap ternary map `T(x ⊗ y ⊗ z) = x S(y) z` and Yang–Baxter operator `R` on `V = X ⊗ X`:
    `hopfHeapTernary`, `hopfHeapYB`, `hopfHeapYBInv`, `hopfHeapYB_comp_inv`, `hopfHeapYBInv_comp`,
    `isYangBaxter_hopfHeapYB`
  - Cup pairing `\cup = \lambda m (1 ⊗ S)` and multiplication `\mu = 1 ⊗ \cup ⊗ 1`:
    `hopfHeapCup`, `hopfHeapMul`, `isAssociativeMul_hopfHeapMul`, `isYICond_hopfHeap`,
    `isIYCond_hopfHeap`, `hopfHeapBraidedAlgebra`, `exists_nontrivial_hopfHeapBraidedAlgebra`
-/

@[expose] public section

open scoped TensorProduct Coalgebra

namespace Papers.arxiv_2305_04173

section HopfHeapDefs

/-- The Hopf heap ternary operation `T : (X ⊗ X) ⊗ X →ₗ[k] X` sending
`(x ⊗ y) ⊗ z ↦ x * S(y) * z`. -/
def hopfHeapTernary (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T3 k X →ₗ[k] X :=
  TensorProduct.lift
    (TensorProduct.lift
      (mkTrilinear (fun x y z ↦ x * HopfAlgebra.antipode k y * z)
        (fun x₁ x₂ y z ↦ by simp [add_mul])
        (fun r x y z ↦ by simp)
        (fun x y₁ y₂ z ↦ by simp [map_add, mul_add, add_mul])
        (fun r x y z ↦ by simp [map_smul])
        (fun x y z₁ z₂ ↦ by simp [mul_add])
        (fun r x y z ↦ by simp)))

@[simp]
theorem hopfHeapTernary_tmul (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X]
    (x y z : X) :
    hopfHeapTernary k X ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x * HopfAlgebra.antipode k y * z :=
  rfl

/-- Right-associated ternary action `X ⊗ (X ⊗ X) →ₗ[k] X` sending `x ⊗ (u ⊗ v) ↦ T((x ⊗ u) ⊗ v)`. -/
def hopfHeapTernaryRight (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    X ⊗[k] T2 k X →ₗ[k] X :=
  hopfHeapTernary k X ∘ₗ (TensorProduct.assoc k X X X).symm.toLinearMap

@[simp]
theorem hopfHeapTernaryRight_tmul (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X]
    (x u v : X) :
    hopfHeapTernaryRight k X (x ⊗ₜ[k] (u ⊗ₜ[k] v)) = x * HopfAlgebra.antipode k u * v :=
  rfl

/-- Componentwise heap action `(X ⊗ X) ⊗ ((X ⊗ X) ⊗ (X ⊗ X)) →ₗ[k] X ⊗ X` sending
`(x ⊗ y) ⊗ ((u₁ ⊗ v₁) ⊗ (u₂ ⊗ v₂)) ↦ T((x ⊗ u₁) ⊗ v₁) ⊗ T((y ⊗ u₂) ⊗ v₂)`. -/
def hopfHeapPairAct (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X ⊗[k] T2 k (T2 k X) →ₗ[k] T2 k X :=
  TensorProduct.map (hopfHeapTernaryRight k X) (hopfHeapTernaryRight k X) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k X X (T2 k X) (T2 k X)).toLinearMap

@[simp]
theorem hopfHeapPairAct_tmul (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X]
    (x y u₁ v₁ u₂ v₂ : X) :
    hopfHeapPairAct k X ((x ⊗ₜ[k] y) ⊗ₜ[k] ((u₁ ⊗ₜ[k] v₁) ⊗ₜ[k] (u₂ ⊗ₜ[k] v₂))) =
      (x * HopfAlgebra.antipode k u₁ * v₁) ⊗ₜ[k] (y * HopfAlgebra.antipode k u₂ * v₂) :=
  rfl

/-- Right-associated 3-fold comultiplication on `T2 k X` sending `z ⊗ w` to
`∑ (z⁽¹⁾ ⊗ w⁽¹⁾) ⊗ ((z⁽²⁾ ⊗ w⁽²⁾) ⊗ (z⁽³⁾ ⊗ w⁽³⁾))`. -/
def hopfHeapComul3Right (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X →ₗ[k] T2 k X ⊗[k] T2 k (T2 k X) :=
  (TensorProduct.tensorTensorTensorComm k X X X X).toLinearMap.lTensor (T2 k X) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k X (T2 k X) X (T2 k X)).toLinearMap ∘ₗ
      TensorProduct.map
        ((Coalgebra.comul (R := k) (A := X)).lTensor X ∘ₗ Coalgebra.comul (R := k) (A := X))
        ((Coalgebra.comul (R := k) (A := X)).lTensor X ∘ₗ Coalgebra.comul (R := k) (A := X))

/-- Left-associated 3-fold flipped comultiplication on `T2 k X` sending `u ⊗ v` to
`∑ ((v⁽¹⁾ ⊗ u⁽¹⁾) ⊗ (v⁽²⁾ ⊗ u⁽²⁾)) ⊗ (u⁽³⁾ ⊗ v⁽³⁾)`. -/
def hopfHeapComul3LeftFlip (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X →ₗ[k] T2 k (T2 k X) ⊗[k] T2 k X :=
  let flipPairs : T2 k (T2 k X) →ₗ[k] T2 k (T2 k X) :=
    TensorProduct.map (TensorProduct.comm k X X).toLinearMap
      (TensorProduct.comm k X X).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm k X X X X).toLinearMap
  flipPairs.rTensor (T2 k X) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k (T2 k X) X (T2 k X) X).toLinearMap ∘ₗ
      TensorProduct.map
        ((Coalgebra.comul (R := k) (A := X)).rTensor X ∘ₗ Coalgebra.comul (R := k) (A := X))
        ((Coalgebra.comul (R := k) (A := X)).rTensor X ∘ₗ Coalgebra.comul (R := k) (A := X))

/-- Rearrangement map `((A₁₂ ⊗ A₃) ⊗ B) ↦ (B ⊗ A₁₂) ⊗ A₃` used in `hopfHeapYBInv`. -/
def hopfHeapInvRearrange (k X : Type*) [CommRing k] [CommRing X] [Algebra k X] :
    (T2 k (T2 k X) ⊗[k] T2 k X) ⊗[k] T2 k X →ₗ[k]
      (T2 k X ⊗[k] T2 k (T2 k X)) ⊗[k] T2 k X :=
  TensorProduct.lift
    (TensorProduct.lift
      (LinearMap.mk₂ k
        (fun (a₁₂ : T2 k (T2 k X)) (a₃ : T2 k X) ↦
          { toFun := fun (b : T2 k X) ↦ (b ⊗ₜ[k] a₁₂) ⊗ₜ[k] a₃
            map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul]
            map_smul' := fun _ _ ↦ by simp [TensorProduct.smul_tmul] })
        (fun _ _ _ ↦ LinearMap.ext fun b ↦ by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
        (fun _ _ _ ↦ LinearMap.ext fun b ↦ by
          simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul])
        (fun _ _ _ ↦ LinearMap.ext fun b ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ LinearMap.ext fun b ↦ by simp [TensorProduct.tmul_smul])))

@[simp]
theorem hopfHeapInvRearrange_tmul (k X : Type*) [CommRing k] [CommRing X] [Algebra k X]
    (a₁₂ : T2 k (T2 k X)) (a₃ b : T2 k X) :
    hopfHeapInvRearrange k X ((a₁₂ ⊗ₜ[k] a₃) ⊗ₜ[k] b) = (b ⊗ₜ[k] a₁₂) ⊗ₜ[k] a₃ :=
  rfl

/-- The Hopf heap Yang–Baxter operator on `V = X ⊗ X` (Section 2.4, lines 488–491), sending
`(x ⊗ y) ⊗ (z ⊗ w)` to
`∑ (z⁽¹⁾ ⊗ w⁽¹⁾) ⊗ (T(x ⊗ z⁽²⁾ ⊗ w⁽²⁾) ⊗ T(y ⊗ z⁽³⁾ ⊗ w⁽³⁾))`. -/
def hopfHeapYB (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k (T2 k X) →ₗ[k] T2 k (T2 k X) :=
  (hopfHeapPairAct k X).lTensor (T2 k X) ∘ₗ
    (TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k (T2 k X))).toLinearMap ∘ₗ
      (TensorProduct.comm k (T2 k X) (T2 k X)).toLinearMap.rTensor (T2 k (T2 k X)) ∘ₗ
        (TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k (T2 k X))).symm.toLinearMap ∘ₗ
          (hopfHeapComul3Right k X).lTensor (T2 k X)

/-- Sweedler expansion of `hopfHeapYB` on pure four-fold tensors `(x ⊗ y) ⊗ (z ⊗ w)`. -/
theorem hopfHeapYB_tmul_repr {k X ι₁ ι₂ : Type*} {κ₁ : ι₁ → Type*} {κ₂ : ι₂ → Type*}
    [CommRing k] [CommRing X] [HopfAlgebra k X] (x y z w : X)
    (rz : Coalgebra.Repr k z ι₁) (rz₂ : ∀ i, Coalgebra.Repr k (rz.right i) (κ₁ i))
    (rw : Coalgebra.Repr k w ι₂) (rw₂ : ∀ a, Coalgebra.Repr k (rw.right a) (κ₂ a)) :
    hopfHeapYB k X ((x ⊗ₜ[k] y) ⊗ₜ[k] (z ⊗ₜ[k] w)) =
      ∑ i ∈ rz.index, ∑ j ∈ (rz₂ i).index, ∑ a ∈ rw.index, ∑ b ∈ (rw₂ a).index,
        (rz.left i ⊗ₜ[k] rw.left a) ⊗ₜ[k]
          (hopfHeapTernary k X ((x ⊗ₜ[k] (rz₂ i).left j) ⊗ₜ[k] (rw₂ a).left b) ⊗ₜ[k]
            hopfHeapTernary k X ((y ⊗ₜ[k] (rz₂ i).right j) ⊗ₜ[k] (rw₂ a).right b)) := by
  simp only [hopfHeapYB, hopfHeapComul3Right, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul]
  rw [← rz.eq, map_sum, TensorProduct.sum_tmul]
  simp only [LinearMap.lTensor_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (rz₂ i).eq, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← rw.eq, map_sum]
  simp only [LinearMap.lTensor_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (rw₂ a).eq]
  simp only [TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
    TensorProduct.assoc_tmul, hopfHeapPairAct_tmul, hopfHeapTernary_tmul]

/-- The inverse Hopf heap Yang–Baxter operator on `V = X ⊗ X`, sending
`(u ⊗ v) ⊗ (p ⊗ q)` to
`∑ (T(p ⊗ v⁽¹⁾ ⊗ u⁽¹⁾) ⊗ T(q ⊗ v⁽²⁾ ⊗ u⁽²⁾)) ⊗ (u⁽³⁾ ⊗ v⁽³⁾)`. -/
def hopfHeapYBInv (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k (T2 k X) →ₗ[k] T2 k (T2 k X) :=
  (hopfHeapPairAct k X).rTensor (T2 k X) ∘ₗ
    hopfHeapInvRearrange k X ∘ₗ
      (hopfHeapComul3LeftFlip k X).rTensor (T2 k X)

/-- Sweedler expansion of `hopfHeapYBInv` on pure four-fold tensors `(u ⊗ v) ⊗ (p ⊗ q)`. -/
theorem hopfHeapYBInv_tmul_repr {k X ι₁ ι₂ : Type*} {κ₁ : ι₁ → Type*} {κ₂ : ι₂ → Type*}
    [CommRing k] [CommRing X] [HopfAlgebra k X] (u v p q : X)
    (ru : Coalgebra.Repr k u ι₁) (ru₁ : ∀ i, Coalgebra.Repr k (ru.left i) (κ₁ i))
    (rv : Coalgebra.Repr k v ι₂) (rv₁ : ∀ a, Coalgebra.Repr k (rv.left a) (κ₂ a)) :
    hopfHeapYBInv k X ((u ⊗ₜ[k] v) ⊗ₜ[k] (p ⊗ₜ[k] q)) =
      ∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index, ∑ a ∈ rv.index, ∑ b ∈ (rv₁ a).index,
        (hopfHeapTernary k X ((p ⊗ₜ[k] (rv₁ a).left b) ⊗ₜ[k] (ru₁ i).left j) ⊗ₜ[k]
          hopfHeapTernary k X ((q ⊗ₜ[k] (rv₁ a).right b) ⊗ₜ[k] (ru₁ i).right j)) ⊗ₜ[k]
          (ru.right i ⊗ₜ[k] rv.right a) := by
  simp only [hopfHeapYBInv, hopfHeapComul3LeftFlip, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.rTensor_tmul, TensorProduct.map_tmul]
  rw [← ru.eq, map_sum, TensorProduct.sum_tmul]
  simp only [LinearMap.rTensor_tmul, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (ru₁ i).eq, TensorProduct.sum_tmul, TensorProduct.sum_tmul]
  simp only [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← rv.eq, map_sum]
  simp only [LinearMap.rTensor_tmul, TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (rv₁ a).eq]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.coe_comp,
    Function.comp_apply, TensorProduct.map_tmul, TensorProduct.comm_tmul,
    hopfHeapInvRearrange_tmul, hopfHeapPairAct_tmul, hopfHeapTernary_tmul]

end HopfHeapDefs

section HopfHeapAlgebraicCalculus

private def heapTheta (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X →ₗ[k] X :=
  TensorProduct.lift (betaSMul k X)

private def heapAlpha (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X →ₗ[k] T2 k X :=
  Coalgebra.comul (R := k) ∘ₗ heapTheta k X

private def quadTensorMap (k X : Type*) [CommRing k] [AddCommGroup X] [Module k X] :
    X →ₗ[k] X →ₗ[k] X →ₗ[k] X →ₗ[k] T2 k (T2 k X) :=
  mkQuadrilinear (fun a b c d ↦ (a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d))
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])

private def alphaCancelPair (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k X :=
  LinearMap.mk₂ k
    (fun a b ↦ heapAlpha k X a * heapAlpha k X ((TensorProduct.comm k X X) b))
    (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp [map_smul])

private def alphaCancelPairSwap (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X] :
    T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k X :=
  LinearMap.mk₂ k
    (fun a b ↦ heapAlpha k X ((TensorProduct.comm k X X) a) * heapAlpha k X b)
    (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp [map_smul])

private noncomputable def hopfHeapYBModel (k X : Type*) [CommRing k] [CommRing X]
    [HopfAlgebra k X] :
    T2 k (T2 k X) →ₗ[k] T2 k (T2 k X) :=
  TensorProduct.lift
    { toFun := fun p ↦
        comulLift (LinearMap.mk₂ k (fun q₁ q₂ ↦ q₁ ⊗ₜ[k] (p * heapAlpha k X q₂))
          (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
          (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
          (fun _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul]))
      map_add' := fun p₁ p₂ ↦
        LinearMap.ext fun q ↦ by
          simp only [LinearMap.add_apply]
          rw [comulLift_eq_sum _ (ℛ k q), comulLift_eq_sum _ (ℛ k q), comulLift_eq_sum _ (ℛ k q),
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [add_mul, TensorProduct.tmul_add]
      map_smul' := fun r p ↦
        LinearMap.ext fun q ↦ by
          simp only [LinearMap.smul_apply, RingHom.id_apply]
          rw [comulLift_eq_sum _ (ℛ k q), comulLift_eq_sum _ (ℛ k q), Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [TensorProduct.tmul_smul] }

private noncomputable def hopfHeapYBInvModel (k X : Type*) [CommRing k] [CommRing X]
    [HopfAlgebra k X] :
    T2 k (T2 k X) →ₗ[k] T2 k (T2 k X) :=
  TensorProduct.lift
    { toFun := fun b ↦
        comulLift (LinearMap.mk₂ k
          (fun a₁ a₂ ↦ (b * heapAlpha k X ((TensorProduct.comm k X X) a₁)) ⊗ₜ[k] a₂)
          (fun _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by simp [map_smul, TensorProduct.smul_tmul])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))
      map_add' := fun b₁ b₂ ↦
        LinearMap.ext fun a ↦ by
          simp only [LinearMap.add_apply]
          rw [comulLift_eq_sum _ (ℛ k a), comulLift_eq_sum _ (ℛ k a), comulLift_eq_sum _ (ℛ k a),
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun r b ↦
        LinearMap.ext fun a ↦ by
          simp only [LinearMap.smul_apply, RingHom.id_apply]
          rw [comulLift_eq_sum _ (ℛ k a), comulLift_eq_sum _ (ℛ k a), Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [TensorProduct.smul_tmul] } ∘ₗ
    (TensorProduct.comm k (T2 k X) (T2 k X)).toLinearMap

variable {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]

private theorem antipode_mul_of_comm (a b : X) :
    HopfAlgebra.antipode k (a * b) = HopfAlgebra.antipode k a * HopfAlgebra.antipode k b := by
  rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]

private theorem comul_antipode_of_cocomm [Coalgebra.IsCocomm k X] (a : X) :
    Coalgebra.comul (R := k) (HopfAlgebra.antipode k a) =
      TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) (Coalgebra.comul a) := by
  simpa only [Coalgebra.comm_comul] using
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := k) (C := X) a

@[simp]
private theorem heapTheta_tmul (z w : X) :
    heapTheta k X (z ⊗ₜ[k] w) = HopfAlgebra.antipode k z * w := rfl

@[simp]
private theorem heapAlpha_tmul (z w : X) :
    heapAlpha k X (z ⊗ₜ[k] w) = Coalgebra.comul (R := k) (HopfAlgebra.antipode k z * w) := rfl

private theorem heapTheta_mul (q r : T2 k X) :
    heapTheta k X (q * r) = heapTheta k X q * heapTheta k X r := by
  induction q using TensorProduct.inductionOn with
  | tmul z₁ w₁ =>
    induction r using TensorProduct.inductionOn with
    | tmul z₂ w₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [heapTheta_tmul, antipode_mul_of_comm]
      ring
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]

private theorem heapAlpha_mul (q r : T2 k X) :
    heapAlpha k X (q * r) = heapAlpha k X q * heapAlpha k X r := by
  rw [heapAlpha, LinearMap.comp_apply, heapTheta_mul, Bialgebra.comul_mul]; rfl

private theorem counit_heapTheta (q : T2 k X) :
    Coalgebra.counit (R := k) (heapTheta k X q) = Coalgebra.counit (R := k) q := by
  induction q using TensorProduct.inductionOn with
  | tmul z w => simp [heapTheta_tmul, Bialgebra.counit_mul, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem heapAlpha_idem (q : T2 k X) :
    heapAlpha k X (heapAlpha k X q) = Coalgebra.counit (R := k) q • (1 : T2 k X) := by
  change Coalgebra.comul (R := k)
      (TensorProduct.lift (betaSMul k X) (Coalgebra.comul (heapTheta k X q))) = _
  rw [lift_betaSMul k X (heapTheta k X q), counit_heapTheta, map_smul, Bialgebra.comul_one]

@[simp]
private theorem quadTensorMap_apply (a b c d : X) :
    quadTensorMap k X a b c d = (a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d) := rfl

private theorem comul_comul_of_cocomm [Coalgebra.IsCocomm k X] (u : X) :
    Coalgebra.comul (R := k) (A := T2 k X) (Coalgebra.comul (R := k) (A := X) u) =
      TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
        (Coalgebra.comul (R := k) u) := by
  rw [TensorProduct.comul_def]
  change (TensorProduct.tensorTensorTensorComm k X X X X)
      (TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
        (Coalgebra.comul (R := k) u)) = _
  let ru := ℛ k u
  let rp := fun i ↦ ℛ k (ru.left i)
  let rq := fun i ↦ ℛ k (ru.right i)
  let rq₁ := fun i f ↦ ℛ k ((rq i).left f)
  have hexp :
      TensorProduct.map (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k))
          (Coalgebra.comul (R := k) u) =
        ∑ i ∈ ru.index, ∑ d ∈ (rp i).index, ∑ f ∈ (rq i).index,
          quadTensorMap k X ((rp i).left d) ((rp i).right d) ((rq i).left f) ((rq i).right f) := by
    nth_rw 1 [← ru.eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, ← (rp i).eq, ← (rq i).eq, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [TensorProduct.tmul_sum]; rfl
  rw [hexp, sum_four_leg_reassoc (quadTensorMap k X) u ru rp rq rq₁, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let emb : T2 k X →ₗ[k] T2 k (T2 k X) :=
    TensorProduct.lift (LinearMap.mk₂ k
      (fun b c ↦ (ru.left i ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] (rq i).right f))
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]))
  have h1 :
      (TensorProduct.tensorTensorTensorComm k X X X X)
        (∑ h ∈ (rq₁ i f).index,
          quadTensorMap k X (ru.left i) ((rq₁ i f).left h) ((rq₁ i f).right h) ((rq i).right f)) =
      emb ((TensorProduct.comm k X X) (Coalgebra.comul ((rq i).left f))) := by
    rw [← (rq₁ i f).eq, map_sum, map_sum, map_sum]; rfl
  have h2 :
      (∑ h ∈ (rq₁ i f).index,
        quadTensorMap k X (ru.left i) ((rq₁ i f).left h) ((rq₁ i f).right h) ((rq i).right f)) =
      emb (Coalgebra.comul ((rq i).left f)) := by
    rw [← (rq₁ i f).eq, map_sum]; rfl
  rw [h1, h2, Coalgebra.comm_comul]

private theorem comul_heapTheta [Coalgebra.IsCocomm k X] (q : T2 k X) :
    Coalgebra.comul (R := k) (heapTheta k X q) =
      TensorProduct.map (heapTheta k X) (heapTheta k X) (Coalgebra.comul (R := k) q) := by
  induction q using TensorProduct.inductionOn with
  | tmul z w =>
    rw [heapTheta_tmul, Bialgebra.comul_mul, comul_antipode_of_cocomm, TensorProduct.comul_tmul]
    induction Coalgebra.comul (R := k) z using TensorProduct.inductionOn with
    | tmul z₁ z₂ =>
      induction Coalgebra.comul (R := k) w using TensorProduct.inductionOn with
      | tmul w₁ w₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add a b ha hb => simp only [TensorProduct.tmul_add, mul_add, map_add, ha, hb]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem comul_heapAlpha [Coalgebra.IsCocomm k X] (q : T2 k X) :
    Coalgebra.comul (R := k) (heapAlpha k X q) =
      TensorProduct.map (heapAlpha k X) (heapAlpha k X) (Coalgebra.comul (R := k) q) := by
  rw [heapAlpha, LinearMap.comp_apply, comul_comul_of_cocomm, comul_heapTheta,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp]

private theorem comm_comul_T2 [Coalgebra.IsCocomm k X] :
    (TensorProduct.comm k (T2 k X) (T2 k X)).toLinearMap ∘ₗ Coalgebra.comul =
      Coalgebra.comul :=
  LinearMap.ext fun t ↦ Coalgebra.comm_comul k t

private noncomputable def reprHeapAlpha [Coalgebra.IsCocomm k X] {ι : Type*} {q : T2 k X}
    (rq : Coalgebra.Repr k q ι) :
    Coalgebra.Repr k (heapAlpha k X q) ι where
  index := rq.index
  left i := heapAlpha k X (rq.left i)
  right i := heapAlpha k X (rq.right i)
  eq := by rw [comul_heapAlpha, ← rq.eq, map_sum]; rfl

@[simp]
private theorem reprHeapAlpha_index [Coalgebra.IsCocomm k X] {ι : Type*} {q : T2 k X}
    (rq : Coalgebra.Repr k q ι) : (reprHeapAlpha rq).index = rq.index := rfl

@[simp]
private theorem reprHeapAlpha_left [Coalgebra.IsCocomm k X] {ι : Type*} {q : T2 k X}
    (rq : Coalgebra.Repr k q ι) (i : ι) :
    (reprHeapAlpha rq).left i = heapAlpha k X (rq.left i) := rfl

@[simp]
private theorem reprHeapAlpha_right [Coalgebra.IsCocomm k X] {ι : Type*} {q : T2 k X}
    (rq : Coalgebra.Repr k q ι) (i : ι) :
    (reprHeapAlpha rq).right i = heapAlpha k X (rq.right i) := rfl

@[simp]
private theorem alphaCancelPair_apply (a b : T2 k X) :
    alphaCancelPair k X a b = heapAlpha k X a * heapAlpha k X ((TensorProduct.comm k X X) b) := rfl

private theorem comul_tmul_sum {ι₁ ι₂ : Type*} (z w : X)
    (rz : Coalgebra.Repr k z ι₁) (rw : Coalgebra.Repr k w ι₂) :
    Coalgebra.comul (R := k) (z ⊗ₜ[k] w) =
      ∑ i ∈ rz.index, ∑ a ∈ rw.index,
        (rz.left i ⊗ₜ[k] rw.left a) ⊗ₜ[k] (rz.right i ⊗ₜ[k] rw.right a) := by
  rw [TensorProduct.comul_tmul, ← rz.eq, ← rw.eq, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]; rfl

private theorem lift_alphaCancelPair (q : T2 k X) :
    TensorProduct.lift (alphaCancelPair k X) (Coalgebra.comul (R := k) q) =
      Coalgebra.counit (R := k) q • (1 : T2 k X) := by
  induction q using TensorProduct.inductionOn with
  | tmul z w =>
    let rz := ℛ k z; let rw := ℛ k w
    rw [comul_tmul_sum z w rz rw, map_sum]
    have hinner :
        (∑ i ∈ rz.index,
          (TensorProduct.lift (alphaCancelPair k X))
            (∑ a ∈ rw.index,
              (rz.left i ⊗ₜ[k] rw.left a) ⊗ₜ[k] (rz.right i ⊗ₜ[k] rw.right a))) =
        Coalgebra.comul (R := k)
          ((∑ i ∈ rz.index, HopfAlgebra.antipode k (rz.left i) * rz.right i) *
            (∑ a ∈ rw.index, rw.left a * HopfAlgebra.antipode k (rw.right a))) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [TensorProduct.lift.tmul, alphaCancelPair_apply, TensorProduct.comm_tmul,
        heapAlpha_tmul, ← Bialgebra.comul_mul]
      congr 1; ring
    rw [hinner, HopfAlgebra.sum_antipode_mul_eq_smul rz,
      HopfAlgebra.sum_mul_antipode_eq_smul rw, smul_mul_smul_comm, mul_one, map_smul,
      Bialgebra.comul_one, TensorProduct.counit_tmul, smul_eq_mul, mul_comm]
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]

@[simp]
private theorem alphaCancelPairSwap_apply (a b : T2 k X) :
    alphaCancelPairSwap k X a b =
      heapAlpha k X ((TensorProduct.comm k X X) a) * heapAlpha k X b := rfl

private theorem lift_alphaCancelPairSwap [Coalgebra.IsCocomm k X] (q : T2 k X) :
    TensorProduct.lift (alphaCancelPairSwap k X) (Coalgebra.comul (R := k) q) =
      Coalgebra.counit (R := k) q • (1 : T2 k X) := by
  let rq := ℛ k q
  have h := lift_alphaCancelPair q
  rw [← (reprComm comm_comul_T2 rq).eq, map_sum] at h
  rw [← rq.eq, map_sum, ← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [TensorProduct.lift.tmul, alphaCancelPairSwap_apply, alphaCancelPair_apply,
    reprComm_left, reprComm_right]
  exact mul_comm _ _

private theorem hopfHeapYB_eq_model [Coalgebra.IsCocomm k X] :
    hopfHeapYB k X = hopfHeapYBModel k X := by
  apply TensorProduct.ext'
  intro p q
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | tmul z w =>
      let rz := ℛ k z
      let rz₂ := fun i ↦ ℛ k (rz.right i)
      let rw := ℛ k w
      let rw₂ := fun a ↦ ℛ k (rw.right a)
      rw [hopfHeapYB_tmul_repr x y z w rz rz₂ rw rw₂]
      change _ = comulLift _ (z ⊗ₜ[k] w)
      rw [comulLift_apply, comul_tmul_sum z w rz rw, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, heapAlpha_tmul,
        Bialgebra.comul_mul, comul_antipode_of_cocomm]
      rw [← (rz₂ i).eq, ← (rw₂ a).eq, map_sum, Finset.sum_mul, Finset.mul_sum,
        TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hopfHeapTernary_tmul, mul_assoc]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

private theorem hopfHeapYB_repr [Coalgebra.IsCocomm k X] {ι : Type*}
    (p q : T2 k X) (rq : Coalgebra.Repr k q ι) :
    hopfHeapYB k X (p ⊗ₜ[k] q) =
      ∑ i ∈ rq.index, rq.left i ⊗ₜ[k] (p * heapAlpha k X (rq.right i)) := by
  rw [hopfHeapYB_eq_model]; exact comulLift_eq_sum _ rq

private theorem hopfHeapYBInv_eq_model [Coalgebra.IsCocomm k X] :
    hopfHeapYBInv k X = hopfHeapYBInvModel k X := by
  apply TensorProduct.ext'
  intro a b
  induction a using TensorProduct.inductionOn with
  | tmul u v =>
    induction b using TensorProduct.inductionOn with
    | tmul p q =>
      let ru := ℛ k u
      let ru₁ := fun i ↦ ℛ k (ru.left i)
      let rv := ℛ k v
      let rv₁ := fun c ↦ ℛ k (rv.left c)
      rw [hopfHeapYBInv_tmul_repr u v p q ru ru₁ rv rv₁]
      change _ = comulLift _ (u ⊗ₜ[k] v)
      rw [comulLift_apply, comul_tmul_sum u v ru rv, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.comm_tmul,
        heapAlpha_tmul, Bialgebra.comul_mul, comul_antipode_of_cocomm]
      rw [← (ru₁ i).eq, ← (rv₁ c).eq, map_sum, Finset.mul_sum, Finset.mul_sum,
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hopfHeapTernary_tmul, mul_assoc]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

private theorem hopfHeapYBInv_repr [Coalgebra.IsCocomm k X] {ι : Type*}
    (a b : T2 k X) (ra : Coalgebra.Repr k a ι) :
    hopfHeapYBInv k X (a ⊗ₜ[k] b) =
      ∑ i ∈ ra.index,
        (b * heapAlpha k X ((TensorProduct.comm k X X) (ra.left i))) ⊗ₜ[k] ra.right i := by
  rw [hopfHeapYBInv_eq_model]; exact comulLift_eq_sum _ ra

end HopfHeapAlgebraicCalculus

section HopfHeapYBProperties

private theorem sum_contract_12_one {k H M ι : Type*} {κ : ι → Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [One H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (β : H →ₗ[k] H →ₗ[k] H)
    (hβ : ∀ a : H, TensorProduct.lift β (Coalgebra.comul a) = Coalgebra.counit (R := k) a • (1 : H))
    (H2 : H →ₗ[k] H →ₗ[k] M) (u : H) (ru : Coalgebra.Repr k u ι)
    (ru₂ : ∀ i, Coalgebra.Repr k (ru.right i) (κ i)) :
    (∑ i ∈ ru.index, ∑ j ∈ (ru₂ i).index, H2 (β (ru.left i) ((ru₂ i).left j)) ((ru₂ i).right j)) =
      H2 1 u := by
  let Φ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M :=
    mkTrilinear (fun x y z ↦ H2 (β x y) z) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by simp)
  obtain ⟨ru₁⟩ : Nonempty (∀ i, Coalgebra.Repr k (ru.left i) (H × H)) :=
    ⟨fun i ↦ ℛ k (ru.left i)⟩
  change (∑ i ∈ ru.index, ∑ j ∈ (ru₂ i).index,
    Φ (ru.left i) ((ru₂ i).left j) ((ru₂ i).right j)) = H2 1 u
  rw [← sum_trilinear_coassoc Φ u ru ru₁ ru₂]
  have hinner : ∀ i ∈ ru.index,
      (∑ j ∈ (ru₁ i).index, Φ ((ru₁ i).left j) ((ru₁ i).right j) (ru.right i)) =
        Coalgebra.counit (R := k) (ru.left i) • H2 1 (ru.right i) := fun i _ ↦ by
    have hsum : (∑ j ∈ (ru₁ i).index, β ((ru₁ i).left j) ((ru₁ i).right j)) =
        Coalgebra.counit (R := k) (ru.left i) • (1 : H) := by
      simpa only [← (ru₁ i).eq, map_sum, TensorProduct.lift.tmul] using hβ (ru.left i)
    change (∑ j ∈ (ru₁ i).index, H2.flip (ru.right i) (β ((ru₁ i).left j) ((ru₁ i).right j))) =
      Coalgebra.counit (R := k) (ru.left i) • H2.flip (ru.right i) 1
    rw [← map_sum, hsum, map_smul, LinearMap.flip_apply]
  rw [Finset.sum_congr rfl hinner]
  exact sum_counit_smul_left (H2 1) u ru

private theorem sum_contract_23_one {k H M ι : Type*} {κ : ι → Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [One H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (β : H →ₗ[k] H →ₗ[k] H)
    (hβ : ∀ a : H, TensorProduct.lift β (Coalgebra.comul a) = Coalgebra.counit (R := k) a • (1 : H))
    (H2 : H →ₗ[k] H →ₗ[k] M) (u : H) (ru : Coalgebra.Repr k u ι)
    (ru₁ : ∀ i, Coalgebra.Repr k (ru.left i) (κ i)) :
    (∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index, H2 ((ru₁ i).left j) (β ((ru₁ i).right j) (ru.right i))) =
      H2 u 1 := by
  let Φ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M :=
    mkTrilinear (fun x y z ↦ H2 x (β y z)) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by simp)
  obtain ⟨ru₂⟩ : Nonempty (∀ i, Coalgebra.Repr k (ru.right i) (H × H)) :=
    ⟨fun i ↦ ℛ k (ru.right i)⟩
  change (∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index,
    Φ ((ru₁ i).left j) ((ru₁ i).right j) (ru.right i)) = H2 u 1
  rw [sum_trilinear_coassoc Φ u ru ru₁ ru₂]
  have hinner : ∀ i ∈ ru.index,
      (∑ j ∈ (ru₂ i).index, Φ (ru.left i) ((ru₂ i).left j) ((ru₂ i).right j)) =
        Coalgebra.counit (R := k) (ru.right i) • H2 (ru.left i) 1 := fun i _ ↦ by
    have hsum : (∑ j ∈ (ru₂ i).index, β ((ru₂ i).left j) ((ru₂ i).right j)) =
        Coalgebra.counit (R := k) (ru.right i) • (1 : H) := by
      simpa only [← (ru₂ i).eq, map_sum, TensorProduct.lift.tmul] using hβ (ru.right i)
    change (∑ j ∈ (ru₂ i).index, H2 (ru.left i) (β ((ru₂ i).left j) ((ru₂ i).right j))) =
      Coalgebra.counit (R := k) (ru.right i) • H2 (ru.left i) 1
    rw [← map_sum, hsum, map_smul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_counit_smul_right (H2.flip 1) u ru

private def heapRightInvAux {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (b : T2 k X) : T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k (T2 k X) :=
  LinearMap.mk₂ k (fun m u ↦ u ⊗ₜ[k] (b * m))
    (fun _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])

@[simp]
private theorem heapRightInvAux_apply {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (b m u : T2 k X) : heapRightInvAux b m u = u ⊗ₜ[k] (b * m) := rfl

private def heapLeftInvAux {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (p : T2 k X) : T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k (T2 k X) :=
  LinearMap.mk₂ k (fun u m ↦ (p * m) ⊗ₜ[k] u)
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])

@[simp]
private theorem heapLeftInvAux_apply {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (p u m : T2 k X) : heapLeftInvAux p u m = (p * m) ⊗ₜ[k] u := rfl

/-- Right-inverse law `R ∘ R⁻¹ = id` for the Hopf heap Yang–Baxter operator on a commutative
cocommutative Hopf algebra `X`. -/
theorem hopfHeapYB_comp_inv (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] :
    hopfHeapYB k X ∘ₗ hopfHeapYBInv k X = LinearMap.id := by
  apply TensorProduct.ext'
  intro a b
  obtain ⟨ra⟩ : Nonempty (Coalgebra.Repr k a (T2 k X × T2 k X)) := ⟨ℛ k a⟩
  obtain ⟨ra₂⟩ : Nonempty (∀ i, Coalgebra.Repr k (ra.right i) (T2 k X × T2 k X)) :=
    ⟨fun i ↦ ℛ k (ra.right i)⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
  rw [hopfHeapYBInv_repr a b ra, map_sum]
  have hstep : ∀ i ∈ ra.index,
      hopfHeapYB k X
          ((b * heapAlpha k X ((TensorProduct.comm k X X) (ra.left i))) ⊗ₜ[k] ra.right i) =
        ∑ j ∈ (ra₂ i).index,
          heapRightInvAux b
            (alphaCancelPairSwap k X (ra.left i) ((reprComm comm_comul_T2 (ra₂ i)).left j))
            ((reprComm comm_comul_T2 (ra₂ i)).right j) := fun i _ ↦ by
    rw [hopfHeapYB_repr _ _ (ra₂ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heapRightInvAux_apply, reprComm_left, reprComm_right, alphaCancelPairSwap_apply, mul_assoc]
  rw [Finset.sum_congr rfl hstep]
  have hc := sum_contract_12_one (alphaCancelPairSwap k X) lift_alphaCancelPairSwap
    (heapRightInvAux b) a ra (fun i ↦ reprComm comm_comul_T2 (ra₂ i))
  simp only [reprComm_index] at hc
  rw [hc, heapRightInvAux_apply, mul_one]

/-- Left-inverse law `R⁻¹ ∘ R = id` for the Hopf heap Yang–Baxter operator on a commutative
cocommutative Hopf algebra `X`. -/
theorem hopfHeapYBInv_comp (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] :
    hopfHeapYBInv k X ∘ₗ hopfHeapYB k X = LinearMap.id := by
  apply TensorProduct.ext'
  intro p q
  obtain ⟨rq⟩ : Nonempty (Coalgebra.Repr k q (T2 k X × T2 k X)) := ⟨ℛ k q⟩
  obtain ⟨rq₁⟩ : Nonempty (∀ i, Coalgebra.Repr k (rq.left i) (T2 k X × T2 k X)) :=
    ⟨fun i ↦ ℛ k (rq.left i)⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
  rw [hopfHeapYB_repr p q rq, map_sum]
  have hstep : ∀ i ∈ rq.index,
      hopfHeapYBInv k X (rq.left i ⊗ₜ[k] (p * heapAlpha k X (rq.right i))) =
        ∑ j ∈ (rq₁ i).index,
          heapLeftInvAux p ((reprComm comm_comul_T2 (rq₁ i)).left j)
            (alphaCancelPairSwap k X ((reprComm comm_comul_T2 (rq₁ i)).right j) (rq.right i)) :=
    fun i _ ↦ by
      rw [hopfHeapYBInv_repr _ _ (rq₁ i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul :
          p * heapAlpha k X (rq.right i) *
              heapAlpha k X ((TensorProduct.comm k X X) ((rq₁ i).left j)) =
            p * (heapAlpha k X ((TensorProduct.comm k X X) ((rq₁ i).left j)) *
              heapAlpha k X (rq.right i)) := by ring
      rw [heapLeftInvAux_apply, reprComm_left, reprComm_right, alphaCancelPairSwap_apply, hmul]
  rw [Finset.sum_congr rfl hstep]
  have hc := sum_contract_23_one (alphaCancelPairSwap k X) lift_alphaCancelPairSwap
    (heapLeftInvAux p) q rq (fun i ↦ reprComm comm_comul_T2 (rq₁ i))
  simp only [reprComm_index] at hc
  rw [hc, heapLeftInvAux_apply, mul_one]

private noncomputable def heapYBLhs3 {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (p : T2 k X) {q : T2 k X} (rq : Coalgebra.Repr k q (T2 k X × T2 k X)) :
    T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k X →ₗ[k] T3 k (T2 k X) :=
  mkTrilinear
    (fun r₁ r₂ r₃ ↦ ∑ i ∈ rq.index,
      (r₁ ⊗ₜ[k] (rq.left i * heapAlpha k X r₂)) ⊗ₜ[k]
        (p * heapAlpha k X (rq.right i) * heapAlpha k X r₃))
    (fun _ _ _ _ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ by simp [TensorProduct.smul_tmul, Finset.smul_sum])
    (fun _ _ _ _ ↦ by
      simp [map_add, mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
        Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
      Finset.smul_sum])
    (fun _ _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum])

@[simp]
private theorem heapYBLhs3_apply {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (p : T2 k X) {q : T2 k X} (rq : Coalgebra.Repr k q (T2 k X × T2 k X)) (r₁ r₂ r₃ : T2 k X) :
    heapYBLhs3 p rq r₁ r₂ r₃ =
      ∑ i ∈ rq.index,
        (r₁ ⊗ₜ[k] (rq.left i * heapAlpha k X r₂)) ⊗ₜ[k]
          (p * heapAlpha k X (rq.right i) * heapAlpha k X r₃) :=
  rfl

private def heapYBRhsInner {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (p q : T2 k X) : T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k X →ₗ[k] T3 k (T2 k X) :=
  mkTrilinear
    (fun r₁ r₂ r₃ ↦ (r₁ ⊗ₜ[k] (p * heapAlpha k X r₂)) ⊗ₜ[k] (q * heapAlpha k X r₃))
    (fun _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul])
    (fun _ _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.tmul_add])
    (fun _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul])

@[simp]
private theorem heapYBRhsInner_apply {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (p q r₁ r₂ r₃ : T2 k X) :
    heapYBRhsInner p q r₁ r₂ r₃ =
      (r₁ ⊗ₜ[k] (p * heapAlpha k X r₂)) ⊗ₜ[k] (q * heapAlpha k X r₃) :=
  rfl

/-- The Yang–Baxter equation for `hopfHeapYB` on `V = X ⊗ X` for any commutative cocommutative
Hopf algebra `X`. -/
theorem isYangBaxter_hopfHeapYB (k X : Type*) [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] :
    IsYangBaxter (hopfHeapYB k X) := by
  rw [isYangBaxter_iff]
  apply TensorProduct.ext'
  intro pq r
  induction pq using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul p q =>
    let rq := ℛ k q
    let rr := ℛ k r
    let rr₁ := fun a ↦ ℛ k (rr.left a)
    let rr₂ := fun a ↦ ℛ k (rr.right a)
    let rr₂₂ := fun a b ↦ ℛ k ((rr₂ a).right b)
    simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul]
    have hLHS :
        leg12 (hopfHeapYB k X)
            (leg23 (hopfHeapYB k X) (hopfHeapYB k X (p ⊗ₜ[k] q) ⊗ₜ[k] r)) =
          ∑ a ∈ rr.index, ∑ c ∈ (rr₁ a).index,
            heapYBLhs3 p rq ((rr₁ a).left c) ((rr₁ a).right c) (rr.right a) := by
      rw [hopfHeapYB_repr p q rq, TensorProduct.sum_tmul, map_sum, map_sum]
      have hexp : ∀ i ∈ rq.index,
          leg12 (hopfHeapYB k X)
              (leg23 (hopfHeapYB k X)
                ((rq.left i ⊗ₜ[k] (p * heapAlpha k X (rq.right i))) ⊗ₜ[k] r)) =
            ∑ a ∈ rr.index, ∑ c ∈ (rr₁ a).index,
              (((rr₁ a).left c ⊗ₜ[k] (rq.left i * heapAlpha k X ((rr₁ a).right c))) ⊗ₜ[k]
                (p * heapAlpha k X (rq.right i) * heapAlpha k X (rr.right a))) := fun i _ ↦ by
        rw [leg23_tmul, hopfHeapYB_repr _ r rr, TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [TensorProduct.assoc_symm_tmul, leg12_tmul, hopfHeapYB_repr _ _ (rr₁ a),
          TensorProduct.sum_tmul]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      rfl
    rw [hLHS, sum_trilinear_coassoc (heapYBLhs3 p rq) r rr rr₁ rr₂]
    have hRHS :
        leg23 (hopfHeapYB k X)
            (leg12 (hopfHeapYB k X)
              ((TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k X)).symm
                (p ⊗ₜ[k] hopfHeapYB k X (q ⊗ₜ[k] r)))) =
          ∑ a ∈ rr.index, ∑ b ∈ (rr₂ a).index,
            heapYBLhs3 p rq (rr.left a) ((rr₂ a).right b) ((rr₂ a).left b) := by
      rw [hopfHeapYB_repr q r rr, TensorProduct.tmul_sum, map_sum, map_sum]
      have hstep1 : ∀ a ∈ rr.index,
          leg12 (hopfHeapYB k X)
              ((TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k X)).symm
                (p ⊗ₜ[k] (rr.left a ⊗ₜ[k] (q * heapAlpha k X (rr.right a))))) =
            ∑ c ∈ (rr₁ a).index,
              heapYBRhsInner p q ((rr₁ a).left c) ((rr₁ a).right c) (rr.right a) :=
        fun a _ ↦ by
          rw [TensorProduct.assoc_symm_tmul, leg12_tmul, hopfHeapYB_repr p (rr.left a) (rr₁ a),
            TensorProduct.sum_tmul]
          rfl
      rw [Finset.sum_congr rfl hstep1, sum_trilinear_coassoc (heapYBRhsInner p q) r rr rr₁ rr₂,
        map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [heapYBRhsInner_apply, leg23_tmul, hopfHeapYB_repr _ _ (rq.mul (reprHeapAlpha (rr₂₂ a b))),
        Coalgebra.Repr.mul_index, reprHeapAlpha_index, Finset.sum_product,
        TensorProduct.tmul_sum, map_sum, heapYBLhs3_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum]
      have hterm : ∀ d ∈ (rr₂₂ a b).index,
          (TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k X)).symm
              (rr.left a ⊗ₜ[k]
                (((rq.mul (reprHeapAlpha (rr₂₂ a b))).left (i, d)) ⊗ₜ[k]
                  (p * heapAlpha k X ((rr₂ a).left b) *
                    heapAlpha k X ((rq.mul (reprHeapAlpha (rr₂₂ a b))).right (i, d))))) =
            Coalgebra.counit (R := k) ((rr₂₂ a b).right d) •
              ((rr.left a ⊗ₜ[k] (rq.left i * heapAlpha k X ((rr₂₂ a b).left d))) ⊗ₜ[k]
                (p * heapAlpha k X (rq.right i) * heapAlpha k X ((rr₂ a).left b))) := fun d _ ↦ by
        simp only [Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right, reprHeapAlpha_left,
          reprHeapAlpha_right, heapAlpha_mul, heapAlpha_idem, mul_smul_comm, mul_one,
          TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul]
        rw [mul_right_comm]
      rw [Finset.sum_congr rfl hterm]
      let ψ : T2 k X →ₗ[k] T3 k (T2 k X) :=
        { toFun := fun u ↦
            (rr.left a ⊗ₜ[k] (rq.left i * heapAlpha k X u)) ⊗ₜ[k]
              (p * heapAlpha k X (rq.right i) * heapAlpha k X ((rr₂ a).left b))
          map_add' := fun _ _ ↦ by simp [map_add, mul_add, TensorProduct.tmul_add,
            TensorProduct.add_tmul]
          map_smul' := fun _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul] }
      exact sum_counit_smul_right ψ ((rr₂ a).right b) (rr₂₂ a b)
    rw [hRHS]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hflip := congr_arg (TensorProduct.lift (heapYBLhs3 p rq (rr.left a)))
      ((rr₂ a).eq.trans (reprComm comm_comul_T2 (rr₂ a)).eq.symm)
    simpa only [map_sum, TensorProduct.lift.tmul, reprComm_index, reprComm_left,
      reprComm_right] using hflip

end HopfHeapYBProperties

section CupAndMultiplication

/-- Cup pairing `∪ = λ ∘ m ∘ (1 ⊗ S) : X ⊗ X →ₗ[k] k` sending `x ⊗ y ↦ λ(x * S(y))`
(Section 2.4, line 497). -/
def hopfHeapCup {k X : Type*} [CommRing k] [Ring X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) : T2 k X →ₗ[k] k :=
  lam ∘ₗ TensorProduct.lift (betaMulS k X)

@[simp]
theorem hopfHeapCup_tmul {k X : Type*} [CommRing k] [Ring X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) (x y : X) :
    hopfHeapCup lam (x ⊗ₜ[k] y) = lam (x * HopfAlgebra.antipode k y) :=
  rfl

/-- Right-factor action of `hopfHeapMul` for fixed `(x, y) ∈ X × X`. -/
def hopfHeapMulInner {k X : Type*} [CommRing k] [Ring X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) (x y : X) : T2 k X →ₗ[k] T2 k X :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun z w ↦ lam (y * HopfAlgebra.antipode k z) • (x ⊗ₜ[k] w))
      (fun _ _ _ ↦ by simp [map_add, mul_add, add_smul])
      (fun _ _ _ ↦ by simp [map_smul, mul_smul])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, smul_add])
      (fun r z w ↦ by rw [TensorProduct.tmul_smul, smul_smul, mul_comm, ← smul_smul]))

/-- Multiplication `μ = 1 ⊗ ∪ ⊗ 1 : (X ⊗ X) ⊗ (X ⊗ X) →ₗ[k] X ⊗ X` sending
`(x ⊗ y) ⊗ (z ⊗ w) ↦ λ(y * S(z)) • (x ⊗ w)` (Section 2.4, line 498). -/
def hopfHeapMul {k X : Type*} [CommRing k] [Ring X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) : T2 k (T2 k X) →ₗ[k] T2 k X :=
  TensorProduct.lift
    (TensorProduct.lift
      (LinearMap.mk₂ k (hopfHeapMulInner lam)
        (fun x₁ x₂ y ↦ by
          apply ext2; intro z w
          simp [hopfHeapMulInner, TensorProduct.add_tmul, smul_add])
        (fun r x y ↦ by
          apply ext2; intro z w
          change lam (y * HopfAlgebra.antipode k z) • ((r • x) ⊗ₜ[k] w) =
            r • (lam (y * HopfAlgebra.antipode k z) • (x ⊗ₜ[k] w))
          rw [← TensorProduct.smul_tmul', smul_smul, mul_comm, ← smul_smul])
        (fun x y₁ y₂ ↦ by
          apply ext2; intro z w
          simp [hopfHeapMulInner, add_mul, map_add, add_smul])
        (fun r x y ↦ by
          apply ext2; intro z w
          simp [hopfHeapMulInner, map_smul, mul_smul])))

@[simp]
theorem hopfHeapMul_tmul {k X : Type*} [CommRing k] [Ring X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) (x y z w : X) :
    hopfHeapMul lam ((x ⊗ₜ[k] y) ⊗ₜ[k] (z ⊗ₜ[k] w)) =
      lam (y * HopfAlgebra.antipode k z) • (x ⊗ₜ[k] w) :=
  rfl

/-- Associativity of `hopfHeapMul lam` for any `k`-linear functional `lam : X →ₗ[k] k`. -/
theorem isAssociativeMul_hopfHeapMul {k X : Type*} [CommRing k] [Ring X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) :
    IsAssociativeMul (hopfHeapMul lam) := by
  rw [isAssociativeMul_iff]
  apply TensorProduct.ext'
  intro pq r
  induction pq using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul p q =>
    induction p using TensorProduct.inductionOn with
    | tmul x₁ x₂ =>
      induction q using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        induction r using TensorProduct.inductionOn with
        | tmul z₁ z₂ =>
          simp only [LinearMap.coe_comp, Function.comp_apply, mul12_tmul, mul23_tmul,
            hopfHeapMul_tmul]
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
            hopfHeapMul_tmul, hopfHeapMul_tmul, smul_smul, smul_smul, mul_comm]
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | add a b ha hb =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

/-- The `YI` compatibility condition `(μ ⊗ 1)(1 ⊗ R)(R ⊗ 1) = R(1 ⊗ μ)` for `hopfHeapMul lam` and
`hopfHeapYB k X` when `lam` is a cointegral on a commutative cocommutative Hopf algebra `X`. -/
theorem isYICond_hopfHeap {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] (lam : Module.Dual k X)
    (hlam : TauCeti.IsLeftCointegral lam ∧ TauCeti.IsRightCointegral lam) :
    IsYICond (hopfHeapMul lam) (hopfHeapYB k X) := by
  rw [isYICond_iff]
  apply TensorProduct.ext'
  intro pq r
  induction pq using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul p q =>
    induction q using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      induction r using TensorProduct.inductionOn with
      | tmul z₁ z₂ =>
        simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, mul23_tmul,
          hopfHeapMul_tmul, TensorProduct.tmul_smul, map_smul]
        let ry₁ := ℛ k y₁
        let ry₂ := ℛ k y₂
        let rz₁ := ℛ k z₁
        let rz₂ := ℛ k z₂
        let rq : Coalgebra.Repr k (y₁ ⊗ₜ[k] y₂) ((X × X) × (X × X)) :=
          { index := ry₁.index ×ˢ ry₂.index
            left ij := ry₁.left ij.1 ⊗ₜ[k] ry₂.left ij.2
            right ij := ry₁.right ij.1 ⊗ₜ[k] ry₂.right ij.2
            eq := by rw [Finset.sum_product, ← comul_tmul_sum y₁ y₂ ry₁ ry₂] }
        let rr : Coalgebra.Repr k (z₁ ⊗ₜ[k] z₂) ((X × X) × (X × X)) :=
          { index := rz₁.index ×ˢ rz₂.index
            left ab := rz₁.left ab.1 ⊗ₜ[k] rz₂.left ab.2
            right ab := rz₁.right ab.1 ⊗ₜ[k] rz₂.right ab.2
            eq := by rw [Finset.sum_product, ← comul_tmul_sum z₁ z₂ rz₁ rz₂] }
        let ry₁z₂ : Coalgebra.Repr k (y₁ ⊗ₜ[k] z₂) ((X × X) × (X × X)) :=
          { index := ry₁.index ×ˢ rz₂.index
            left ib := ry₁.left ib.1 ⊗ₜ[k] rz₂.left ib.2
            right ib := ry₁.right ib.1 ⊗ₜ[k] rz₂.right ib.2
            eq := by rw [Finset.sum_product, ← comul_tmul_sum y₁ z₂ ry₁ rz₂] }
        rw [hopfHeapYB_repr p (y₁ ⊗ₜ[k] y₂) rq, TensorProduct.sum_tmul, map_sum, map_sum]
        have hstep : ∀ ij ∈ rq.index,
            mul12 (hopfHeapMul lam)
                (leg23 (hopfHeapYB k X)
                  ((rq.left ij ⊗ₜ[k] (p * heapAlpha k X (rq.right ij))) ⊗ₜ[k] (z₁ ⊗ₜ[k] z₂))) =
              ∑ ab ∈ rr.index,
                lam (ry₂.left ij.2 * HopfAlgebra.antipode k (rz₁.left ab.1)) •
                  ((ry₁.left ij.1 ⊗ₜ[k] rz₂.left ab.2) ⊗ₜ[k]
                    (p * Coalgebra.comul (R := k)
                      ((HopfAlgebra.antipode k (ry₁.right ij.1) * rz₂.right ab.2) *
                        (ry₂.right ij.2 * HopfAlgebra.antipode k (rz₁.right ab.1))))) := by
          intro ij _
          rw [leg23_tmul, hopfHeapYB_repr _ _ rr, TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun ab _ ↦ ?_
          simp only [rq, rr, TensorProduct.assoc_symm_tmul, mul12_tmul, hopfHeapMul_tmul,
            TensorProduct.smul_tmul', heapAlpha_tmul, mul_assoc, ← Bialgebra.comul_mul]
          congr 2
          congr 1
          congr 1
          ring
        rw [Finset.sum_congr rfl hstep]
        simp only [rq, rr, Finset.sum_product]
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
        rw [hopfHeapYB_repr p (y₁ ⊗ₜ[k] z₂) ry₁z₂]
        simp only [ry₁z₂, Finset.sum_product, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        let embed : X →ₗ[k] T2 k (T2 k X) :=
          { toFun := fun u ↦
              (ry₁.left i ⊗ₜ[k] rz₂.left b) ⊗ₜ[k]
                (p * Coalgebra.comul (R := k)
                  ((HopfAlgebra.antipode k (ry₁.right i) * rz₂.right b) * u))
            map_add' := fun _ _ ↦ by
              simp [mul_add, map_add, TensorProduct.tmul_add]
            map_smul' := fun _ _ ↦ by
              simp [map_smul, TensorProduct.tmul_smul] }
        let rSz₁ : Coalgebra.Repr k (HopfAlgebra.antipode k z₁) (X × X) :=
          { index := rz₁.index
            left a := HopfAlgebra.antipode k (rz₁.left a)
            right a := HopfAlgebra.antipode k (rz₁.right a)
            eq := by rw [comul_antipode_of_cocomm, ← rz₁.eq, map_sum]; rfl }
        let ru := ry₂.mul rSz₁
        have hcoin := congr_arg embed (hlam.2.sum ru)
        rw [map_sum, map_smul, Coalgebra.Repr.mul_index, Finset.sum_product,
          Finset.sum_comm] at hcoin
        have hcoin' :
            ∑ a ∈ rz₁.index, ∑ j ∈ ry₂.index,
              lam (ry₂.left j * HopfAlgebra.antipode k (rz₁.left a)) •
                embed (ry₂.right j * HopfAlgebra.antipode k (rz₁.right a)) =
              lam (y₂ * HopfAlgebra.antipode k z₁) • embed 1 := by
          simpa only [map_smul, ru, rSz₁, Coalgebra.Repr.mul_left,
            Coalgebra.Repr.mul_right] using hcoin
        simpa only [embed, LinearMap.coe_mk, AddHom.coe_mk, mul_one, heapAlpha_tmul] using hcoin'
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | add a b ha hb =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]

private def heapIYMidAux {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) (x₁ x₂ y₁ y₂ : X) : X →ₗ[k] X →ₗ[k] X →ₗ[k] T2 k X :=
  mkTrilinear
    (fun v₁ m v₂ ↦
      lam (x₂ * HopfAlgebra.antipode k y₁ * m) • ((x₁ * v₁) ⊗ₜ[k] (y₂ * v₂)))
    (fun _ _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul, smul_add])
    (fun r _ _ _ ↦ by
      rw [mul_smul_comm, ← TensorProduct.smul_tmul', smul_smul, mul_comm, ← smul_smul])
    (fun _ _ _ _ ↦ by simp [mul_add, map_add, add_smul])
    (fun _ _ _ _ ↦ by simp [map_smul, mul_smul])
    (fun _ _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add, smul_add])
    (fun r _ _ _ ↦ by
      rw [mul_smul_comm, TensorProduct.tmul_smul, smul_smul, mul_comm, ← smul_smul])

@[simp]
private theorem heapIYMidAux_apply {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    (lam : X →ₗ[k] k) (x₁ x₂ y₁ y₂ v₁ m v₂ : X) :
    heapIYMidAux lam x₁ x₂ y₁ y₂ v₁ m v₂ =
      lam (x₂ * HopfAlgebra.antipode k y₁ * m) • ((x₁ * v₁) ⊗ₜ[k] (y₂ * v₂)) :=
  rfl

/-- The `IY` compatibility condition `(1 ⊗ μ)(R ⊗ 1)(1 ⊗ R) = R(μ ⊗ 1)` for `hopfHeapMul lam` and
`hopfHeapYB k X` for any `lam : X →ₗ[k] k` on a commutative cocommutative Hopf algebra `X`. -/
theorem isIYCond_hopfHeap {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] (lam : X →ₗ[k] k) :
    IsIYCond (hopfHeapMul lam) (hopfHeapYB k X) := by
  rw [isIYCond_iff]
  apply TensorProduct.ext'
  intro pq r
  induction pq using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul p q =>
    induction p using TensorProduct.inductionOn with
    | tmul x₁ x₂ =>
      induction q using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        simp only [LinearMap.coe_comp, Function.comp_apply, mul12_tmul, hopfHeapMul_tmul]
        rw [← TensorProduct.smul_tmul', map_smul]
        let rr := ℛ k r
        let rr₂ := fun a ↦ ℛ k (rr.right a)
        rw [leg23_tmul, hopfHeapYB_repr (y₁ ⊗ₜ[k] y₂) r rr, TensorProduct.tmul_sum, map_sum,
          map_sum, map_sum, hopfHeapYB_repr (x₁ ⊗ₜ[k] y₂) r rr, Finset.smul_sum]
        have hLHS_reassoc :
            (∑ a ∈ rr.index,
              mul23 (hopfHeapMul lam)
                (leg12 (hopfHeapYB k X)
                  ((TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k X)).symm
                    ((x₁ ⊗ₜ[k] x₂) ⊗ₜ[k]
                      (rr.left a ⊗ₜ[k] ((y₁ ⊗ₜ[k] y₂) * heapAlpha k X (rr.right a))))))) =
            ∑ a ∈ rr.index, ∑ b ∈ (rr₂ a).index,
              rr.left a ⊗ₜ[k]
                hopfHeapMul lam
                  (((x₁ ⊗ₜ[k] x₂) * heapAlpha k X ((rr₂ a).left b)) ⊗ₜ[k]
                    ((y₁ ⊗ₜ[k] y₂) * heapAlpha k X ((rr₂ a).right b))) := by
          let rr₁ := fun a ↦ ℛ k (rr.left a)
          have h1 : ∀ a ∈ rr.index,
              mul23 (hopfHeapMul lam)
                (leg12 (hopfHeapYB k X)
                  ((TensorProduct.assoc k (T2 k X) (T2 k X) (T2 k X)).symm
                    ((x₁ ⊗ₜ[k] x₂) ⊗ₜ[k]
                      (rr.left a ⊗ₜ[k] ((y₁ ⊗ₜ[k] y₂) * heapAlpha k X (rr.right a)))))) =
              ∑ c ∈ (rr₁ a).index,
                (rr₁ a).left c ⊗ₜ[k]
                  hopfHeapMul lam
                    (((x₁ ⊗ₜ[k] x₂) * heapAlpha k X ((rr₁ a).right c)) ⊗ₜ[k]
                      ((y₁ ⊗ₜ[k] y₂) * heapAlpha k X (rr.right a))) := fun a _ ↦ by
            rw [TensorProduct.assoc_symm_tmul, leg12_tmul, hopfHeapYB_repr _ _ (rr₁ a),
              TensorProduct.sum_tmul, map_sum]
            rfl
          rw [Finset.sum_congr rfl h1]
          let Φ : T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k X →ₗ[k] T2 k (T2 k X) :=
            mkTrilinear
              (fun r₁ r₂ r₃ ↦ r₁ ⊗ₜ[k]
                hopfHeapMul lam
                  (((x₁ ⊗ₜ[k] x₂) * heapAlpha k X r₂) ⊗ₜ[k]
                    ((y₁ ⊗ₜ[k] y₂) * heapAlpha k X r₃)))
              (fun _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
              (fun _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
              (fun _ _ _ _ ↦ by
                simp [map_add, mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
              (fun _ _ _ _ ↦ by
                simp [map_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul])
              (fun _ _ _ _ ↦ by
                simp [map_add, mul_add, TensorProduct.tmul_add])
              (fun _ _ _ _ ↦ by
                simp [map_smul, TensorProduct.tmul_smul])
          exact sum_trilinear_coassoc Φ r rr rr₁ rr₂
        rw [hLHS_reassoc]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_smul]
        congr 1
        let u := heapTheta k X (rr.right a)
        let ru := ℛ k u
        let ru₁ := fun i ↦ ℛ k (ru.left i)
        let ru₂ := fun i ↦ ℛ k (ru.right i)
        have hθ :
            (∑ b ∈ (rr₂ a).index,
              hopfHeapMul lam
                (((x₁ ⊗ₜ[k] x₂) * heapAlpha k X ((rr₂ a).left b)) ⊗ₜ[k]
                   ((y₁ ⊗ₜ[k] y₂) * heapAlpha k X ((rr₂ a).right b)))) =
            ∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index, ∑ l ∈ (ru₂ i).index,
              lam (x₂ * HopfAlgebra.antipode k y₁ *
                  betaMulS k X ((ru₁ i).right j) ((ru₂ i).left l)) •
                ((x₁ * (ru₁ i).left j) ⊗ₜ[k] (y₂ * (ru₂ i).right l)) := by
          let pairMap : X →ₗ[k] X →ₗ[k] T2 k X :=
            LinearMap.mk₂ k
              (fun u₁ u₂ ↦ hopfHeapMul lam
                (((x₁ ⊗ₜ[k] x₂) * Coalgebra.comul (R := k) u₁) ⊗ₜ[k]
                  ((y₁ ⊗ₜ[k] y₂) * Coalgebra.comul (R := k) u₂)))
              (fun _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.add_tmul])
              (fun _ _ _ ↦ by simp [map_smul, TensorProduct.smul_tmul])
              (fun _ _ _ ↦ by simp [map_add, mul_add, TensorProduct.tmul_add])
              (fun _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul])
          have hco_θ := congr_arg (TensorProduct.lift pairMap) (comul_heapTheta (rr.right a))
          rw [← ru.eq, ← (rr₂ a).eq, map_sum, map_sum, map_sum] at hco_θ
          simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul] at hco_θ
          dsimp only [pairMap, LinearMap.mk₂_apply] at hco_θ
          dsimp only [heapAlpha, LinearMap.comp_apply]
          rw [← hco_θ]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← (ru₁ i).eq, ← (ru₂ i).eq, Finset.mul_sum, TensorProduct.sum_tmul, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, TensorProduct.tmul_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            hopfHeapMul_tmul, antipode_mul_of_comm, betaMulS_apply]
          have hring :
              (x₂ * (ru₁ i).right j) *
                  (HopfAlgebra.antipode k y₁ * HopfAlgebra.antipode k ((ru₂ i).left l)) =
                x₂ * HopfAlgebra.antipode k y₁ *
                  ((ru₁ i).right j * HopfAlgebra.antipode k ((ru₂ i).left l)) := by ring
          rw [hring]
        rw [hθ]
        have hmid := sum_contract_middle_pair (betaMulS k X) (lift_betaMulS k X)
          (heapIYMidAux lam x₁ x₂ y₁ y₂) u ru ru₁ ru₂
        simp only [heapIYMidAux_apply, mul_one, ← Finset.smul_sum] at hmid
        rw [hmid]
        congr 1
        dsimp only [heapAlpha, LinearMap.comp_apply]
        rw [← ru.eq, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun i _ ↦ Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
      | add a b ha hb =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

/-- The braided algebra structure on `T2 k X = X ⊗ X` induced by a cointegral `lam` on a
commutative and cocommutative Hopf algebra `X` (Section 2.4, lines 480–499). -/
def hopfHeapBraidedAlgebra {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] (lam : Module.Dual k X)
    (hlam : TauCeti.IsLeftCointegral lam ∧ TauCeti.IsRightCointegral lam) :
    BraidedAlgebra k (T2 k X) where
  mul := hopfHeapMul lam
  yb := hopfHeapYB k X
  ybInv := hopfHeapYBInv k X
  yb_comp_ybInv := hopfHeapYB_comp_inv k X
  ybInv_comp_yb := hopfHeapYBInv_comp k X
  mul_assoc := isAssociativeMul_hopfHeapMul lam
  yb_eq := isYangBaxter_hopfHeapYB k X
  yi_cond := isYICond_hopfHeap lam hlam
  iy_cond := isIYCond_hopfHeap lam

@[simp]
theorem hopfHeapBraidedAlgebra_mul {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] (lam : Module.Dual k X)
    (hlam : TauCeti.IsLeftCointegral lam ∧ TauCeti.IsRightCointegral lam) :
    (hopfHeapBraidedAlgebra lam hlam).mul = hopfHeapMul lam := rfl

@[simp]
theorem hopfHeapBraidedAlgebra_yb {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] (lam : Module.Dual k X)
    (hlam : TauCeti.IsLeftCointegral lam ∧ TauCeti.IsRightCointegral lam) :
    (hopfHeapBraidedAlgebra lam hlam).yb = hopfHeapYB k X := rfl

@[simp]
theorem hopfHeapBraidedAlgebra_ybInv {k X : Type*} [CommRing k] [CommRing X] [HopfAlgebra k X]
    [Coalgebra.IsCocomm k X] (lam : Module.Dual k X)
    (hlam : TauCeti.IsLeftCointegral lam ∧ TauCeti.IsRightCointegral lam) :
    (hopfHeapBraidedAlgebra lam hlam).ybInv = hopfHeapYBInv k X := rfl

/-- On a commutative group algebra `MonoidAlgebra k G`, `hopfHeapYB` acts on basis pairs by the
group-heap rack formula `(x ⊗ y) ⊗ (z ⊗ w) ↦ (z ⊗ w) ⊗ ((x * z⁻¹ * w) ⊗ (y * z⁻¹ * w))`. -/
theorem hopfHeapYB_monoidAlgebra_single (k G : Type*) [CommRing k] [CommGroup G] (x y z w : G) :
    hopfHeapYB k (MonoidAlgebra k G)
        ((MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single y (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single z (1 : k) ⊗ₜ[k] MonoidAlgebra.single w (1 : k))) =
      (MonoidAlgebra.single z (1 : k) ⊗ₜ[k] MonoidAlgebra.single w (1 : k)) ⊗ₜ[k]
        (MonoidAlgebra.single (x * z⁻¹ * w) (1 : k) ⊗ₜ[k]
          MonoidAlgebra.single (y * z⁻¹ * w) (1 : k)) := by
  simp only [hopfHeapYB, hopfHeapComul3Right, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) z).comul_eq_tmul_self,
    (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) w).comul_eq_tmul_self,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
    TensorProduct.assoc_tmul, hopfHeapPairAct_tmul, MonoidAlgebra.antipode_single,
    HopfAlgebra.antipode_one, MonoidAlgebra.single_mul_single, one_mul]

private noncomputable def pairGroupCoeff {k G : Type*} [CommRing k] (a₀ b₀ : G) :
    T2 k (MonoidAlgebra k G) →ₗ[k] k :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun a b ↦
        (Finsupp.lapply a₀ ∘ₗ (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := G)).toLinearMap) a *
          (Finsupp.lapply b₀ ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := G)).toLinearMap) b)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))

private noncomputable def quadGroupCoeff {k G : Type*} [CommRing k] (a₀ b₀ c₀ d₀ : G) :
    T2 k (T2 k (MonoidAlgebra k G)) →ₗ[k] k :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun p q ↦ pairGroupCoeff a₀ b₀ p * pairGroupCoeff c₀ d₀ q)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))

/-- Non-degeneracy witness for `hopfHeapBraidedAlgebra` on the commutative cocommutative group
Hopf algebra `MonoidAlgebra k (Multiplicative ℤ)`: the multiplication is non-zero and the
Yang–Baxter operator is distinct from both the identity and the tensor flip. -/
theorem exists_nontrivial_hopfHeapBraidedAlgebra (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ A : BraidedAlgebra k (T2 k (MonoidAlgebra k (Multiplicative ℤ))),
      A.mul ≠ 0 ∧ A.yb ≠ LinearMap.id ∧ A.yb ≠ (TensorProduct.comm k _ _).toLinearMap := by
  let G := Multiplicative ℤ
  let g0 : G := Multiplicative.ofAdd 0
  let g1 : G := Multiplicative.ofAdd 1
  let g2 : G := Multiplicative.ofAdd 2
  let e : G → MonoidAlgebra k G := fun g ↦ MonoidAlgebra.single g (1 : k)
  let lam : Module.Dual k (MonoidAlgebra k G) := (MonoidAlgebra.basis G k).coord 1
  have hlam : TauCeti.IsLeftCointegral lam ∧ TauCeti.IsRightCointegral lam :=
    ⟨TauCeti.isLeftCointegral_monoidAlgebra_coord_one,
      TauCeti.isRightCointegral_monoidAlgebra_coord_one⟩
  refine ⟨hopfHeapBraidedAlgebra lam hlam, ?_, ?_, ?_⟩
  · intro h
    have h1 := congr_arg (pairGroupCoeff g0 g0) (LinearMap.congr_fun h
      ((e g0 ⊗ₜ[k] e g0) ⊗ₜ[k] (e g0 ⊗ₜ[k] e g0)))
    have hlam1 : lam (MonoidAlgebra.single (1 : G) (1 : k)) = 1 := by
      simp [lam, ← MonoidAlgebra.basis_apply]
    simp only [hopfHeapBraidedAlgebra_mul, hopfHeapMul_tmul, e, MonoidAlgebra.antipode_single,
      HopfAlgebra.antipode_one, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel, hlam1,
      one_smul, LinearMap.zero_apply, map_zero, pairGroupCoeff, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lapply_apply,
      Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · intro h
    have h1 := congr_arg (quadGroupCoeff g1 g1 g0 g0) (LinearMap.congr_fun h
      ((e g0 ⊗ₜ[k] e g0) ⊗ₜ[k] (e g1 ⊗ₜ[k] e g1)))
    have hne10 : g1 ≠ g0 := by decide
    have hid : g0 * g1⁻¹ * g1 = g0 := by simp [mul_assoc]
    simp only [hopfHeapBraidedAlgebra_yb, e, hopfHeapYB_monoidAlgebra_single, hid,
      LinearMap.id_apply, quadGroupCoeff, pairGroupCoeff, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lapply_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne10,
      zero_mul, mul_one] at h1
    exact one_ne_zero h1
  · intro h
    have h1 := congr_arg (quadGroupCoeff g1 g2 g1 g1) (LinearMap.congr_fun h
      ((e g0 ⊗ₜ[k] e g0) ⊗ₜ[k] (e g1 ⊗ₜ[k] e g2)))
    have hne10 : g1 ≠ g0 := by decide
    have hcalc : g0 * g1⁻¹ * g2 = g1 := by decide
    simp only [hopfHeapBraidedAlgebra_yb, e, hopfHeapYB_monoidAlgebra_single, hcalc,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, quadGroupCoeff, pairGroupCoeff,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lapply_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne10, mul_zero, mul_one] at h1
    exact one_ne_zero h1

end CupAndMultiplication

end Papers.arxiv_2305_04173
