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

public import Papers.arxiv_2305_04173.CoalgebraHelpers
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.HopfAlgebra.Integral.Basic

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Braided Algebras from Hopf Algebras

This module formalizes Hopf algebra integrals and the braided algebra construction on a Hopf
algebra `H` (Sections 2.2–2.3 of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology*, `arXiv:2305.04173v5`), under standard Lean axioms:

- `leftIntegral_eq_rightIntegral_of_comm`: coincidence of canonical `TauCeti.leftIntegral k H` and
  `TauCeti.rightIntegral k H` for commutative Hopf algebras (Section 2.2).
- `hopfAdjointYB`: the left-adjoint Yang–Baxter operator
  `R_H(x ⊗ y) = y⁽¹⁾ ⊗ (S(y⁽²⁾) * x * y⁽³⁾)`.
- `isYICond_hopfAdjointYB`, `isIYCond_hopfAdjointYB`, and `isYangBaxter_hopfAdjointYB`: the `YI`,
  `IY`, and Yang–Baxter equations for `hopfAdjointYB` on any Hopf algebra `H`.
- `hopfAdjointYBInv`, `hopfAdjointYB_comp_inv`, `hopfAdjointYBInv_comp`: two-sided inverse when
  the antipode `S` admits a `k`-linear inverse `SInv`.
- `hopfBraidedAlgebra`, `hopfBraidedAlgebraOfBijectiveAntipode`, `hopfBraidedAlgebraOfBijectiveYB`,
  `hopfBraidedAlgebraOfInvolutory`, `hopfBraidedAlgebraOfComm`, `hopfBraidedAlgebraOfCocomm`,
  `groupAlgebraBraidedAlgebra`, `hopfAdjointYB_monoidAlgebra_single`, and
  `exists_nontrivial_hopfBraidedAlgebra`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 2.2: `TauCeti.leftIntegral`, `TauCeti.rightIntegral`,
  `leftIntegral_eq_rightIntegral_of_comm`, `antipode_comp_antipode_of_comm`,
  `antipode_comp_antipode_of_cocomm`.
- `YBHoch_arXiv_v3.tex`, Section 2.3:
  `hopfAdjointYB`, `isYICond_hopfAdjointYB`, `isIYCond_hopfAdjointYB`, `isYangBaxter_hopfAdjointYB`,
  `hopfAdjointYBInv`, `hopfAdjointYB_comp_inv`, `hopfAdjointYBInv_comp`, `hopfBraidedAlgebra`,
  `hopfBraidedAlgebraOfBijectiveAntipode`, `hopfBraidedAlgebraOfBijectiveYB`,
  `hopfBraidedAlgebraOfInvolutory`, `hopfBraidedAlgebraOfComm`, `hopfBraidedAlgebraOfCocomm`,
  `groupAlgebraBraidedAlgebra`, `hopfAdjointYB_monoidAlgebra_single`,
  `exists_nontrivial_hopfBraidedAlgebra`.
-/

@[expose] public section

open scoped TensorProduct Coalgebra

namespace Papers.arxiv_2305_04173

section HopfBraidedAlgebra

/-- The left-adjoint Yang–Baxter operator on a Hopf algebra `H`:
`R_H(x ⊗ y) = y⁽¹⁾ ⊗ (S(y⁽²⁾) * x * y⁽³⁾)`. -/
def hopfAdjointYB (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    T2 k H →ₗ[k] T2 k H :=
  TensorProduct.lift
    { toFun := fun x ↦
        (TensorProduct.lift
          (LinearMap.mk₂ k (fun u v ↦ HopfAlgebra.antipode k u * x * v)
            (fun u₁ u₂ v ↦ by simp [map_add, add_mul])
            (fun r u v ↦ by simp [map_smul])
            (fun u v₁ v₂ ↦ by simp [mul_add])
            (fun r u v ↦ by simp))).lTensor H ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply]
        induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [LinearMap.lTensor_tmul]
          induction Coalgebra.comul (R := k) y₂ using TensorProduct.inductionOn with
          | tmul y₂₁ y₂₂ =>
            simp [add_mul, mul_add, TensorProduct.tmul_add]
          | add a b ha hb =>
            simp only [map_add, TensorProduct.tmul_add, ha, hb]; exact add_add_add_comm _ _ _ _
        | add a b ha hb => simp only [map_add, ha, hb]; exact add_add_add_comm _ _ _ _
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
        induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [LinearMap.lTensor_tmul]
          induction Coalgebra.comul (R := k) y₂ using TensorProduct.inductionOn with
          | tmul y₂₁ y₂₂ =>
            simp [TensorProduct.tmul_smul]
          | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, smul_add, ha, hb]
        | add a b ha hb => simp only [map_add, smul_add, ha, hb] }

@[simp]
theorem hopfAdjointYB_tmul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] (x y : H) :
    hopfAdjointYB k H (x ⊗ₜ[k] y) =
      ((TensorProduct.lift
        (LinearMap.mk₂ k (fun u v ↦ HopfAlgebra.antipode k u * x * v)
          (fun u₁ u₂ v ↦ by simp [map_add, add_mul])
          (fun r u v ↦ by simp [map_smul])
          (fun u v₁ v₂ ↦ by simp [mul_add])
          (fun r u v ↦ by simp))).lTensor H)
        ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y)) :=
  rfl

private theorem hopfAdjointYB_tmul_repr {k H ι : Type*} {κ : ι → Type*}
    [CommRing k] [Ring H] [HopfAlgebra k H] (x y : H)
    (ry : Coalgebra.Repr k y ι) (ry₂ : ∀ i, Coalgebra.Repr k (ry.right i) (κ i)) :
    hopfAdjointYB k H (x ⊗ₜ[k] y) =
      ∑ i ∈ ry.index, ∑ j ∈ (ry₂ i).index,
        ry.left i ⊗ₜ[k]
          (HopfAlgebra.antipode k ((ry₂ i).left j) * x * (ry₂ i).right j) := by
  rw [hopfAdjointYB_tmul, ← ry.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (ry₂ i).eq]
  simp [TensorProduct.tmul_sum]

private theorem hopfAdjointYB_tmul_repr_left {k H ι : Type*} {κ : ι → Type*}
    [CommRing k] [Ring H] [HopfAlgebra k H] (x y : H)
    (ry : Coalgebra.Repr k y ι) (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (κ i)) :
    hopfAdjointYB k H (x ⊗ₜ[k] y) =
      ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
        (ry₁ i).left j ⊗ₜ[k]
          (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) := by
  have hco := Coalgebra.sum_tmul_tmul_eq ry ry₁ (fun i ↦ ℛ k (ry.right i))
  rw [hopfAdjointYB_tmul_repr x y ry (fun i ↦ ℛ k (ry.right i))]
  let ψ : (H ⊗[k] (H ⊗[k] H)) →ₗ[k] T2 k H :=
    (TensorProduct.lift
      (LinearMap.mk₂ k (fun u v ↦ HopfAlgebra.antipode k u * x * v)
        (fun u₁ u₂ v ↦ by simp [map_add, add_mul])
        (fun r u v ↦ by simp [map_smul])
        (fun u v₁ v₂ ↦ by simp [mul_add])
        (fun r u v ↦ by simp))).lTensor H
  simpa only [map_sum, ψ, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply] using (congr_arg ψ hco).symm

/-- The `YICond` compatibility condition `(μ ⊗ 1)(1 ⊗ R_H)(R_H ⊗ 1) = R_H(1 ⊗ μ)` for any Hopf
algebra `H`. -/
theorem isYICond_hopfAdjointYB (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    IsYICond (LinearMap.mul' k H) (hopfAdjointYB k H) := by
  rw [isYICond_iff]
  apply ext3
  intro x y z
  let ry := ℛ k y
  let ry₂ (i : H × H) := ℛ k (ry.right i)
  let rz := ℛ k z
  let rz₂ (a : H × H) := ℛ k (rz.right a)
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, mul23_tmul,
    LinearMap.mul'_apply]
  have hLHS :
      mul12 (LinearMap.mul' k H)
        (leg23 (hopfAdjointYB k H) (hopfAdjointYB k H (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      ∑ i ∈ ry.index, ∑ j ∈ (ry₂ i).index, ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
        (ry.left i * rz.left a) ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₂ a).left b) *
            (HopfAlgebra.antipode k ((ry₂ i).left j) * x * (ry₂ i).right j) *
            (rz₂ a).right b) := by
    rw [hopfAdjointYB_tmul_repr x y ry ry₂]
    simp only [TensorProduct.sum_tmul, map_sum, leg23_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hopfAdjointYB_tmul_repr _ z rz rz₂, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    simp
  rw [hLHS, hopfAdjointYB_tmul_repr x (y * z) (ry.mul rz) (fun p ↦ (ry₂ p.1).mul (rz₂ p.2))]
  rw [Coalgebra.Repr.mul_index, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Coalgebra.Repr.mul_index, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    HopfAlgebra.antipode_mul_antidistrib, mul_assoc]

private theorem isIYCond_hopfAdjointYB_aux {k : Type*} {H : Type*}
    [CommRing k] [Ring H] [HopfAlgebra k H] (x y z : H)
    (rz : Coalgebra.Repr k z (H × H))
    (rz₁ : ∀ a, Coalgebra.Repr k (rz.left a) (H × H))
    (rz₁₂ : ∀ a c, Coalgebra.Repr k ((rz₁ a).right c) (H × H))
    (rz₂ : ∀ a, Coalgebra.Repr k (rz.right a) (H × H)) :
    (∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
      (rz₁ a).left c ⊗ₜ[k]
        (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d *
          (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b))) =
    ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
      rz.left a ⊗ₜ[k] (HopfAlgebra.antipode k ((rz₂ a).left b) * (x * y) * (rz₂ a).right b) := by
  let raw : H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
    { toFun := fun u ↦ mkQuadrilinear
        (fun w₁ w₂ v₁ v₂ ↦ u ⊗ₜ[k] (HopfAlgebra.antipode k w₁ * x *
          ((w₂ * HopfAlgebra.antipode k v₁) * y * v₂)))
        (fun a₁ a₂ b c d ↦ by
          simp [map_add, add_mul, TensorProduct.tmul_add])
        (fun r a b c d ↦ by
          simp [map_smul, TensorProduct.tmul_smul])
        (fun a b₁ b₂ c d ↦ by simp [add_mul, mul_add, TensorProduct.tmul_add])
        (fun r a b c d ↦ by simp [TensorProduct.tmul_smul])
        (fun a b c₁ c₂ d ↦ by
          simp [map_add, add_mul, mul_add, TensorProduct.tmul_add])
        (fun r a b c d ↦ by
          simp [map_smul, TensorProduct.tmul_smul])
        (fun a b c d₁ d₂ ↦ by simp [mul_add, TensorProduct.tmul_add])
        (fun r a b c d ↦ by simp [TensorProduct.tmul_smul])
      map_add' := fun u₁ u₂ ↦ by
        ext w₁ w₂ v₁ v₂
        simp [TensorProduct.add_tmul]
      map_smul' := fun r u ↦ by
        ext w₁ w₂ v₁ v₂
        simp [TensorProduct.smul_tmul] }
  let step1 : H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
    { toFun := fun u ↦ comulLift₃ (raw u)
      map_add' := fun u₁ u₂ ↦ by ext w₁ w₂ v; simp
      map_smul' := fun r u ↦ by ext w₁ w₂ v; simp }
  let Φz : H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H := comulLift₂ step1
  have hΦz : ∀ (u : H) {w v : H}
      (rw : Coalgebra.Repr k w (H × H)) (rv : Coalgebra.Repr k v (H × H)),
      Φz u w v =
        ∑ d ∈ rw.index, ∑ b ∈ rv.index,
          u ⊗ₜ[k] (HopfAlgebra.antipode k (rw.left d) * x *
            ((rw.right d * HopfAlgebra.antipode k (rv.left b)) * y * rv.right b)) := by
    intro u w v rw rv
    rw [comulLift₂_apply, comulLift_eq_sum (step1 u) rw, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact comulLift_eq_sum (raw u (rw.left d) (rw.right d)) rv
  have hrew :
      (∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
        (rz₁ a).left c ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d *
            (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b))) =
      ∑ a ∈ rz.index, ∑ c ∈ (rz₁ a).index,
        Φz ((rz₁ a).left c) ((rz₁ a).right c) (rz.right a) := by
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm, hΦz _ (rz₁₂ a c) (rz₂ a)]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [mul_assoc]
  rw [hrew, sum_trilinear_coassoc Φz z rz rz₁ rz₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsub :
      (∑ b ∈ (rz₂ a).index,
        ∑ d ∈ (ℛ k ((rz₂ a).left b)).index, ∑ b_1 ∈ (ℛ k ((rz₂ a).right b)).index,
          rz.left a ⊗ₜ[k]
            (HopfAlgebra.antipode k ((ℛ k ((rz₂ a).left b)).left d) * x *
              (((ℛ k ((rz₂ a).left b)).right d *
                HopfAlgebra.antipode k ((ℛ k ((rz₂ a).right b)).left b_1)) *
                y * (ℛ k ((rz₂ a).right b)).right b_1))) =
      ∑ b ∈ (rz₂ a).index,
        rz.left a ⊗ₜ[k] (HopfAlgebra.antipode k ((rz₂ a).left b) * (x * y) * (rz₂ a).right b) := by
    let K3 : H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
      mkTrilinear
        (fun u m v ↦ rz.left a ⊗ₜ[k] (HopfAlgebra.antipode k u * x * (m * y * v)))
        (fun u₁ u₂ m v ↦ by simp [map_add, add_mul, TensorProduct.tmul_add])
        (fun r u m v ↦ by simp [map_smul, TensorProduct.tmul_smul])
        (fun u m₁ m₂ v ↦ by simp [add_mul, mul_add, TensorProduct.tmul_add])
        (fun r u m v ↦ by simp [TensorProduct.tmul_smul])
        (fun u m v₁ v₂ ↦ by simp [mul_add, TensorProduct.tmul_add])
        (fun r u m v ↦ by simp [TensorProduct.tmul_smul])
    have hmid := sum_contract_middle_pair (betaMulS k H) (lift_betaMulS k H) K3 (rz.right a)
      (rz₂ a) (fun b ↦ ℛ k ((rz₂ a).left b)) (fun b ↦ ℛ k ((rz₂ a).right b))
    simpa only [K3, mkTrilinear_apply, betaMulS_apply, one_mul, mul_assoc]
      using hmid
  rw [← hsub]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact hΦz (rz.left a) (ℛ k ((rz₂ a).left b)) (ℛ k ((rz₂ a).right b))

/-- The `IYCond` compatibility condition `(1 ⊗ μ)(R_H ⊗ 1)(1 ⊗ R_H) = R_H(μ ⊗ 1)` for any Hopf
algebra `H`. -/
theorem isIYCond_hopfAdjointYB (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    IsIYCond (LinearMap.mul' k H) (hopfAdjointYB k H) := by
  rw [isIYCond_iff]
  apply ext3
  intro x y z
  let rz := ℛ k z
  let rz₁ (a : H × H) := ℛ k (rz.left a)
  let rz₁₂ (a : H × H) (c : H × H) := ℛ k ((rz₁ a).right c)
  let rz₂ (a : H × H) := ℛ k (rz.right a)
  simp only [LinearMap.coe_comp, Function.comp_apply, mul12_tmul, LinearMap.mul'_apply]
  rw [hopfAdjointYB_tmul_repr (x * y) z rz rz₂]
  have hLHS :
      mul23 (LinearMap.mul' k H) (leg12 (hopfAdjointYB k H)
        (leg23 (hopfAdjointYB k H) ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) =
      ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
        (rz₁ a).left c ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d *
            (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b)) := by
    rw [leg23_tmul, hopfAdjointYB_tmul_repr y z rz rz₂]
    simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, leg12_tmul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hopfAdjointYB_tmul_repr x (rz.left a) (rz₁ a) (rz₁₂ a)]
    simp [TensorProduct.sum_tmul]
  rw [hLHS]
  exact isIYCond_hopfAdjointYB_aux x y z rz rz₁ rz₁₂ rz₂

section YBHelpers

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

private def ybCore (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H where
  toFun z₁ := mkQuadrilinear
    (fun z₂ z₃ z₄ z₅ ↦ ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
      (z₁ ⊗ₜ[k] (HopfAlgebra.antipode k z₂ * (ry₁ i).left j * z₃)) ⊗ₜ[k]
        (HopfAlgebra.antipode k z₄ *
          (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * z₅))
    (fun _ _ _ _ _ ↦ by
      simp [map_add, add_mul, TensorProduct.tmul_add, TensorProduct.add_tmul,
        Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by
      simp [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul, Finset.smul_sum])
    (fun _ _ _ _ _ ↦ by
      simp [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul, Finset.smul_sum])
    (fun _ _ _ _ _ ↦ by simp [map_add, add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, Finset.smul_sum])
  map_add' _ _ := by ext; simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [TensorProduct.smul_tmul, Finset.smul_sum]

@[simp]
private theorem ybCore_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ z₂ z₃ z₄ z₅ : H) :
    ybCore x ry ry₁ z₁ z₂ z₃ z₄ z₅ =
      ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
        (z₁ ⊗ₜ[k] (HopfAlgebra.antipode k z₂ * (ry₁ i).left j * z₃)) ⊗ₜ[k]
          (HopfAlgebra.antipode k z₄ *
            (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * z₅) := rfl

private def ybStepL (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H where
  toFun z₁ := comulLift₃ (ybCore x ry ry₁ z₁)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def ybPhiZ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  comulLift₂ (ybStepL x ry ry₁)

private theorem ybPhiZ_eq_sum (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) {u v : H}
    (ru : Coalgebra.Repr k u (H × H)) (rv : Coalgebra.Repr k v (H × H)) :
    ybPhiZ x ry ry₁ z₁ u v =
      ∑ d ∈ ru.index, ∑ b ∈ rv.index,
        ybCore x ry ry₁ z₁ (ru.left d) (ru.right d) (rv.left b) (rv.right b) := by
  rw [ybPhiZ, comulLift₂_apply, comulLift_eq_sum (ybStepL x ry ry₁ z₁) ru, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun d _ ↦
    comulLift_eq_sum (ybCore x ry ry₁ z₁ (ru.left d) (ru.right d)) rv

private def ybRhsRaw (x y : H) : H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H where
  toFun z₁ := mkQuadrilinear
    (fun z₂ z₃ p q ↦ (TensorProduct.assoc k H H H).symm
      (z₁ ⊗ₜ[k] hopfAdjointYB k H
        ((HopfAlgebra.antipode k z₂ * x * z₃) ⊗ₜ[k] (HopfAlgebra.antipode k p * y * q))))
    (fun _ _ _ _ _ ↦ by
      simp [ add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by
      simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by
      simp [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by
      simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by
      simp [add_mul, TensorProduct.tmul_add, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add, -hopfAdjointYB_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, -hopfAdjointYB_tmul])
  map_add' _ _ := by ext; simp [TensorProduct.add_tmul, -hopfAdjointYB_tmul]
  map_smul' _ _ := by ext; simp [TensorProduct.smul_tmul, -hopfAdjointYB_tmul]

private def ybRhsStep (x y : H) : H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H where
  toFun z₁ := comulLift₃ (ybRhsRaw x y z₁)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def ybPsiZ (x y : H) : H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  comulLift₂ (ybRhsStep x y)

private theorem ybPsiZ_eq_sum (x y z₁ : H) {u v : H}
    (ru : Coalgebra.Repr k u (H × H)) (rv : Coalgebra.Repr k v (H × H)) :
    ybPsiZ x y z₁ u v =
      ∑ d ∈ ru.index, ∑ b ∈ rv.index,
        (TensorProduct.assoc k H H H).symm
          (z₁ ⊗ₜ[k] hopfAdjointYB k H
            ((HopfAlgebra.antipode k (ru.left d) * x * ru.right d) ⊗ₜ[k]
              (HopfAlgebra.antipode k (rv.left b) * y * rv.right b))) := by
  rw [ybPsiZ, comulLift₂_apply, comulLift_eq_sum (ybRhsStep x y z₁) ru, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun d _ ↦
    comulLift_eq_sum (ybRhsRaw x y z₁ (ru.left d) (ru.right d)) rv

private def ybQ3Of (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m p₂ p₃ : H) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  mkTrilinear
    (fun q₁ q₂ q₃ ↦ ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
      (z₁ ⊗ₜ[k] (HopfAlgebra.antipode k p₃ * (ry₁ i).left j * q₁)) ⊗ₜ[k]
        (HopfAlgebra.antipode k q₂ * HopfAlgebra.antipode k ((ry₁ i).right j) *
          HopfAlgebra.antipode k (HopfAlgebra.antipode k p₂) *
          (HopfAlgebra.antipode k u₁ * x * m) * (ry.right i * q₃)))
    (fun _ _ _ _ ↦ by
      simp [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul, Finset.smul_sum])
    (fun _ _ _ _ ↦ by simp [map_add, add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum])
    (fun _ _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ by simp [TensorProduct.tmul_smul, Finset.smul_sum])

@[simp]
private theorem ybQ3Of_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m p₂ p₃ q₁ q₂ q₃ : H) :
    ybQ3Of x ry ry₁ z₁ u₁ m p₂ p₃ q₁ q₂ q₃ =
      ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
        (z₁ ⊗ₜ[k] (HopfAlgebra.antipode k p₃ * (ry₁ i).left j * q₁)) ⊗ₜ[k]
          (HopfAlgebra.antipode k q₂ * HopfAlgebra.antipode k ((ry₁ i).right j) *
            HopfAlgebra.antipode k (HopfAlgebra.antipode k p₂) *
            (HopfAlgebra.antipode k u₁ * x * m) * (ry.right i * q₃)) := rfl

private def ybVMidQ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m : H) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  mkTrilinear (fun p₂ p₃ q ↦ comul3Lift (ybQ3Of x ry ry₁ z₁ u₁ m p₂ p₃) q)
    (fun a₁ a₂ b _ ↦ by
      have h : ybQ3Of x ry ry₁ z₁ u₁ m (a₁ + a₂) b =
          ybQ3Of x ry ry₁ z₁ u₁ m a₁ b + ybQ3Of x ry ry₁ z₁ u₁ m a₂ b := by
        ext; simp [map_add, add_mul, mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      simp [h])
    (fun r a b _ ↦ by
      have h : ybQ3Of x ry ry₁ z₁ u₁ m (r • a) b = r • ybQ3Of x ry ry₁ z₁ u₁ m a b := by
        ext; simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]
      simp [h])
    (fun a b₁ b₂ _ ↦ by
      have h : ybQ3Of x ry ry₁ z₁ u₁ m a (b₁ + b₂) =
          ybQ3Of x ry ry₁ z₁ u₁ m a b₁ + ybQ3Of x ry ry₁ z₁ u₁ m a b₂ := by
        ext; simp [map_add, add_mul, TensorProduct.tmul_add, TensorProduct.add_tmul,
          Finset.sum_add_distrib]
      simp [h])
    (fun r a b _ ↦ by
      have h : ybQ3Of x ry ry₁ z₁ u₁ m a (r • b) = r • ybQ3Of x ry ry₁ z₁ u₁ m a b := by
        ext; simp [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul, Finset.smul_sum]
      simp [h])
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)

@[simp]
private theorem ybVMidQ_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m p₂ p₃ q : H) :
    ybVMidQ x ry ry₁ z₁ u₁ m p₂ p₃ q = comul3Lift (ybQ3Of x ry ry₁ z₁ u₁ m p₂ p₃) q := rfl

private theorem ybVMidQ_add₁ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ u₁' m : H) :
    ybVMidQ x ry ry₁ z₁ (u₁ + u₁') m =
      ybVMidQ x ry ry₁ z₁ u₁ m + ybVMidQ x ry ry₁ z₁ u₁' m := by
  ext p₂ p₃ q
  have h : ybQ3Of x ry ry₁ z₁ (u₁ + u₁') m p₂ p₃ =
      ybQ3Of x ry ry₁ z₁ u₁ m p₂ p₃ + ybQ3Of x ry ry₁ z₁ u₁' m p₂ p₃ := by
    ext; simp [map_add, add_mul, mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  simp [h]

private theorem ybVMidQ_smul₁ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) (r : k) (u₁ m : H) :
    ybVMidQ x ry ry₁ z₁ (r • u₁) m = r • ybVMidQ x ry ry₁ z₁ u₁ m := by
  ext p₂ p₃ q
  have h : ybQ3Of x ry ry₁ z₁ (r • u₁) m p₂ p₃ = r • ybQ3Of x ry ry₁ z₁ u₁ m p₂ p₃ := by
    ext; simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]
  simp [h]

private theorem ybVMidQ_add₂ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m₁ m₂ : H) :
    ybVMidQ x ry ry₁ z₁ u₁ (m₁ + m₂) =
      ybVMidQ x ry ry₁ z₁ u₁ m₁ + ybVMidQ x ry ry₁ z₁ u₁ m₂ := by
  ext p₂ p₃ q
  have h : ybQ3Of x ry ry₁ z₁ u₁ (m₁ + m₂) p₂ p₃ =
      ybQ3Of x ry ry₁ z₁ u₁ m₁ p₂ p₃ + ybQ3Of x ry ry₁ z₁ u₁ m₂ p₂ p₃ := by
    ext; simp [add_mul, mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  simp [h]

private theorem ybVMidQ_smul₂ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) (r : k) (u₁ m : H) :
    ybVMidQ x ry ry₁ z₁ u₁ (r • m) = r • ybVMidQ x ry ry₁ z₁ u₁ m := by
  ext p₂ p₃ q
  have h : ybQ3Of x ry ry₁ z₁ u₁ (r • m) p₂ p₃ = r • ybQ3Of x ry ry₁ z₁ u₁ m p₂ p₃ := by
    ext; simp [TensorProduct.tmul_smul, Finset.smul_sum]
  simp [h]

private def ybVStep (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m : H) :
    H →ₗ[k] H →ₗ[k] T3 k H :=
  comulLift (ybVMidQ x ry ry₁ z₁ u₁ m)

private theorem ybVStep_add₁ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ u₁' m : H) :
    ybVStep x ry ry₁ z₁ (u₁ + u₁') m =
      ybVStep x ry ry₁ z₁ u₁ m + ybVStep x ry ry₁ z₁ u₁' m := by
  simp [ybVStep, ybVMidQ_add₁]

private theorem ybVStep_smul₁ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) (r : k) (u₁ m : H) :
    ybVStep x ry ry₁ z₁ (r • u₁) m = r • ybVStep x ry ry₁ z₁ u₁ m := by
  simp [ybVStep, ybVMidQ_smul₁]

private theorem ybVStep_add₂ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m₁ m₂ : H) :
    ybVStep x ry ry₁ z₁ u₁ (m₁ + m₂) =
      ybVStep x ry ry₁ z₁ u₁ m₁ + ybVStep x ry ry₁ z₁ u₁ m₂ := by
  simp [ybVStep, ybVMidQ_add₂]

private theorem ybVStep_smul₂ (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) (r : k) (u₁ m : H) :
    ybVStep x ry ry₁ z₁ u₁ (r • m) = r • ybVStep x ry ry₁ z₁ u₁ m := by
  simp [ybVStep, ybVMidQ_smul₂]

private def ybH3_1 (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  mkTrilinear (fun u₁ m v' ↦ comulLift (ybVStep x ry ry₁ z₁ u₁ m) v')
    (fun a₁ a₂ m v' ↦ by rw [ybVStep_add₁]; simp)
    (fun r a m v' ↦ by rw [ybVStep_smul₁]; simp)
    (fun u₁ m₁ m₂ v' ↦ by rw [ybVStep_add₂]; simp)
    (fun r u₁ m v' ↦ by rw [ybVStep_smul₂]; simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)

@[simp]
private theorem ybH3_1_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ m v' : H) :
    ybH3_1 x ry ry₁ z₁ u₁ m v' = comulLift (ybVStep x ry ry₁ z₁ u₁ m) v' := rfl

private def ybV3 (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ u₂ : H) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  mkTrilinear (fun p₁ p₂₃ q ↦ ybVStep x ry ry₁ z₁ u₁ (betaMulS k H u₂ p₁) p₂₃ q)
    (fun a₁ a₂ b' c ↦ by rw [map_add, ybVStep_add₂]; rfl)
    (fun r a' b' c ↦ by rw [map_smul, ybVStep_smul₂]; rfl)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)

@[simp]
private theorem ybV3_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁ u₂ p₁ p₂₃ q : H) :
    ybV3 x ry ry₁ z₁ u₁ u₂ p₁ p₂₃ q =
      ybVStep x ry ry₁ z₁ u₁ (betaMulS k H u₂ p₁) p₂₃ q := rfl

private def ybH2_2 (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ : H) :
    H →ₗ[k] H →ₗ[k] T3 k H :=
  LinearMap.mk₂ k (fun u₁p₂ v'' ↦ comulLift (ybVMidQ x ry ry₁ z₁ u₁p₂ 1 1) v'')
    (fun a₁ a₂ v'' ↦ by rw [ybVMidQ_add₁]; simp)
    (fun r a' v'' ↦ by rw [ybVMidQ_smul₁]; simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp]
private theorem ybH2_2_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ u₁p₂ v'' : H) :
    ybH2_2 x ry ry₁ z₁ u₁p₂ v'' = comulLift (ybVMidQ x ry ry₁ z₁ u₁p₂ 1 1) v'' := rfl

private def ybU3 (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ w₁ : H) :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T3 k H :=
  mkTrilinear (fun p₂ p₃ q ↦ ybVMidQ x ry ry₁ z₁ (betaMulS k H w₁ p₂) 1 1 p₃ q)
    (fun a₁ a₂ b' c ↦ by rw [map_add, ybVMidQ_add₁]; rfl)
    (fun r a' b' c ↦ by rw [map_smul, ybVMidQ_smul₁]; rfl)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)

@[simp]
private theorem ybU3_apply (x : H) {y : H} (ry : Coalgebra.Repr k y (H × H))
    (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H)) (z₁ w₁ p₂ p₃ q : H) :
    ybU3 x ry ry₁ z₁ w₁ p₂ p₃ q =
      ybVMidQ x ry ry₁ z₁ (betaMulS k H w₁ p₂) 1 1 p₃ q := rfl

private theorem isYangBaxter_hopfAdjointYB_aux (x y z : H)
    (ry : Coalgebra.Repr k y (H × H)) (ry₁ : ∀ i, Coalgebra.Repr k (ry.left i) (H × H))
    (rz : Coalgebra.Repr k z (H × H))
    (rz₁ : ∀ a, Coalgebra.Repr k (rz.left a) (H × H))
    (rz₁₂ : ∀ a c, Coalgebra.Repr k ((rz₁ a).right c) (H × H))
    (rz₂ : ∀ a, Coalgebra.Repr k (rz.right a) (H × H)) :
    (∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index, ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
      ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
      ((rz₁ a).left c ⊗ₜ[k]
        (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * (ry₁ i).left j * (rz₁₂ a c).right d)) ⊗ₜ[k]
        (HopfAlgebra.antipode k ((rz₂ a).left b) *
          (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * (rz₂ a).right b)) =
    ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
      leg23 (hopfAdjointYB k H)
        (((rz₁ a).left c ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d)) ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b)) := by
  have hLHS_eq :
      (∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index, ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
        ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
        ((rz₁ a).left c ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * (ry₁ i).left j *
            (rz₁₂ a c).right d)) ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₂ a).left b) *
            (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * (rz₂ a).right b)) =
      ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
        ybPhiZ x ry ry₁ (rz.left a) ((rz₂ a).left b) ((rz₂ a).right b) := by
    have h0 :
        (∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index, ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
          ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
          ((rz₁ a).left c ⊗ₜ[k]
            (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * (ry₁ i).left j *
              (rz₁₂ a c).right d)) ⊗ₜ[k]
            (HopfAlgebra.antipode k ((rz₂ a).left b) *
              (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * (rz₂ a).right b)) =
        ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
          ybCore x ry ry₁ ((rz₁ a).left c) ((rz₁₂ a c).left d) ((rz₁₂ a c).right d)
            ((rz₂ a).left b) ((rz₂ a).right b) := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      rfl
    have h1 :
        (∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
          ybCore x ry ry₁ ((rz₁ a).left c) ((rz₁₂ a c).left d) ((rz₁₂ a c).right d)
            ((rz₂ a).left b) ((rz₂ a).right b)) =
        ∑ a ∈ rz.index, ∑ c ∈ (rz₁ a).index,
          ybPhiZ x ry ry₁ ((rz₁ a).left c) ((rz₁ a).right c) (rz.right a) := by
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      exact (ybPhiZ_eq_sum x ry ry₁ ((rz₁ a).left c) (rz₁₂ a c) (rz₂ a)).symm
    rw [h0, h1, sum_trilinear_coassoc (ybPhiZ x ry ry₁) z rz rz₁ rz₂]
  rw [hLHS_eq]
  have hRHS_eq :
      (∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
        leg23 (hopfAdjointYB k H)
          (((rz₁ a).left c ⊗ₜ[k]
            (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d)) ⊗ₜ[k]
            (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b))) =
      ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
        ybPsiZ x y (rz.left a) ((rz₂ a).left b) ((rz₂ a).right b) := by
    have h1 :
        (∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
          leg23 (hopfAdjointYB k H)
            (((rz₁ a).left c ⊗ₜ[k]
              (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d)) ⊗ₜ[k]
              (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b))) =
        ∑ a ∈ rz.index, ∑ c ∈ (rz₁ a).index,
          ybPsiZ x y ((rz₁ a).left c) ((rz₁ a).right c) (rz.right a) := by
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm, ybPsiZ_eq_sum x y ((rz₁ a).left c) (rz₁₂ a c) (rz₂ a)]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [leg23_tmul]
    rw [h1, sum_trilinear_coassoc (ybPsiZ x y) z rz rz₁ rz₂]
  rw [hRHS_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let w := rz.right a
  let rw := rz₂ a
  let ru (b : H × H) := ℛ k (rw.left b)
  let rv (b : H × H) := ℛ k (rw.right b)
  let rp (b : H × H) (e : H × H) := ℛ k ((rv b).left e)
  let rp₂ (b : H × H) (e : H × H) (f : H × H) := ℛ k ((rp b e).right f)
  let rq (b : H × H) (e : H × H) := ℛ k ((rv b).right e)
  let rq₁ (b : H × H) (e : H × H) (f : H × H) := ℛ k ((rq b e).left f)
  have hvMid_eq : ∀ u₁ m p₂ p₃ q : H,
      (∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
        ∑ h ∈ (ℛ k q).index, ∑ m_1 ∈ (ℛ k ((ℛ k q).left h)).index,
        (rz.left a ⊗ₜ[k]
          (HopfAlgebra.antipode k p₃ * (ry₁ i).left j *
            (ℛ k ((ℛ k q).left h)).left m_1)) ⊗ₜ[k]
          (HopfAlgebra.antipode k ((ℛ k ((ℛ k q).left h)).right m_1) *
            HopfAlgebra.antipode k ((ry₁ i).right j) *
            HopfAlgebra.antipode k (HopfAlgebra.antipode k p₂) *
            (HopfAlgebra.antipode k u₁ * x * m) * (ry.right i * (ℛ k q).right h))) =
      comul3Lift (ybQ3Of x ry ry₁ (rz.left a) u₁ m p₂ p₃) q := by
    intro u₁ m p₂ p₃ q
    rw [comul3Lift_eq_sum_left (ybQ3Of x ry ry₁ (rz.left a) u₁ m p₂ p₃) (ℛ k q)
      (fun h ↦ ℛ k ((ℛ k q).left h))]
    simp only [ybQ3Of_apply]
    rw [Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hRHS_expand :
      (∑ b ∈ rw.index, ybPsiZ x y (rz.left a) (rw.left b) (rw.right b)) =
      ∑ b ∈ rw.index, ∑ d ∈ (ru b).index, ∑ e ∈ (rv b).index,
        ybH3_1 x ry ry₁ (rz.left a) ((ru b).left d)
          (betaMulS k H ((ru b).right d) ((rv b).left e)) ((rv b).right e) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ybPsiZ_eq_sum x y (rz.left a) (ru b) (rv b)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hV3_L :
        (∑ e ∈ (rv b).index,
          (TensorProduct.assoc k H H H).symm
            (rz.left a ⊗ₜ[k]
              hopfAdjointYB k H
                ((HopfAlgebra.antipode k ((ru b).left d) * x * (ru b).right d) ⊗ₜ[k]
                  (HopfAlgebra.antipode k ((rv b).left e) * y * (rv b).right e)))) =
        ∑ e ∈ (rv b).index, ∑ f ∈ (rp b e).index,
          ybV3 x ry ry₁ (rz.left a) ((ru b).left d) ((ru b).right d)
            ((rp b e).left f) ((rp b e).right f) ((rv b).right e) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hR := hopfAdjointYB_tmul_repr_left
        (HopfAlgebra.antipode k ((ru b).left d) * x * (ru b).right d)
        (HopfAlgebra.antipode k ((rv b).left e) * y * (rv b).right e)
        (((reprAntipode (rp b e)).mul ry).mul (rq b e))
        (fun t ↦ ((reprAntipode (rp₂ b e t.1.1)).mul (ry₁ t.1.2)).mul (rq₁ b e t.2))
      rw [hR, TensorProduct.tmul_sum, map_sum]
      simp only [Coalgebra.Repr.mul_index, reprAntipode_index, Finset.sum_product]
      simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [ybV3_apply, ybVStep,
        comulLift_eq_sum (ybVMidQ x ry ry₁ (rz.left a) ((ru b).left d)
          (betaMulS k H ((ru b).right d) ((rp b e).left f))) (rp₂ b e f),
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
      rw [ybVMidQ_apply, ← hvMid_eq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
        reprAntipode_left, reprAntipode_right, HopfAlgebra.antipode_mul_antidistrib,
        betaMulS_apply, mul_assoc]
      rfl
    rw [hV3_L, sum_trilinear_coassoc
      (ybV3 x ry ry₁ (rz.left a) ((ru b).left d) ((ru b).right d))
      (rw.right b) (rv b) (rp b) (rq b)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ybH3_1_apply, comulLift_eq_sum (ybVStep x ry ry₁ (rz.left a) ((ru b).left d)
      (betaMulS k H ((ru b).right d) ((rv b).left e))) (rq b e)]
    rfl
  rw [hRHS_expand, sum_contract_middle_pair (betaMulS k H) (lift_betaMulS k H)
    (ybH3_1 x ry ry₁ (rz.left a)) w rw ru rv]
  have hStep2_rew :
      (∑ b ∈ rw.index, ybH3_1 x ry ry₁ (rz.left a) (rw.left b) 1 (rw.right b)) =
      ∑ b ∈ rw.index, ∑ e ∈ (rv b).index,
        ybH2_2 x ry ry₁ (rz.left a)
          (betaMulS k H (rw.left b) ((rv b).left e)) ((rv b).right e) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ybH3_1_apply, comulLift_eq_sum (ybVStep x ry ry₁ (rz.left a) (rw.left b) 1) (rv b)]
    have hU3 :
        (∑ e ∈ (rv b).index,
          ybVStep x ry ry₁ (rz.left a) (rw.left b) 1 ((rv b).left e) ((rv b).right e)) =
        ∑ e ∈ (rv b).index, ∑ f ∈ (rp b e).index,
          ybU3 x ry ry₁ (rz.left a) (rw.left b)
            ((rp b e).left f) ((rp b e).right f) ((rv b).right e) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [ybVStep,
        comulLift_eq_sum (ybVMidQ x ry ry₁ (rz.left a) (rw.left b) 1) (rp b e),
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [ybU3_apply, ybVMidQ_apply, ybVMidQ_apply]
      have hq3 :
          ybQ3Of x ry ry₁ (rz.left a) (rw.left b) 1 ((rp b e).left f) ((rp b e).right f) =
            ybQ3Of x ry ry₁ (rz.left a)
              (betaMulS k H (rw.left b) ((rp b e).left f)) 1 1 ((rp b e).right f) := by
        ext q₁ q₂ q₃
        simp only [ybQ3Of_apply, betaMulS_apply, HopfAlgebra.antipode_one,
          HopfAlgebra.antipode_mul_antidistrib, mul_one, mul_assoc]
      rw [hq3]
    rw [hU3, sum_trilinear_coassoc (ybU3 x ry ry₁ (rz.left a) (rw.left b))
      (rw.right b) (rv b) (rp b) (rq b)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ybH2_2_apply, comulLift_eq_sum (ybVMidQ x ry ry₁ (rz.left a)
      (betaMulS k H (rw.left b) ((rv b).left e)) 1 1) (rq b e)]
    simp only [ybU3_apply]
  rw [hStep2_rew, sum_contract_12 (betaMulS k H) (lift_betaMulS k H)
    (ybH2_2 x ry ry₁ (rz.left a)) w rw rv]
  rw [ybH2_2_apply, comulLift_eq_sum (ybVMidQ x ry ry₁ (rz.left a) 1 1 1) rw]
  have hLHS_G4 :
      (∑ b ∈ rw.index, ybPhiZ x ry ry₁ (rz.left a) (rw.left b) (rw.right b)) =
      ∑ b ∈ rw.index, ∑ d ∈ (ru b).index, ∑ f ∈ (rv b).index,
        ybCore x ry ry₁ (rz.left a)
          ((ru b).left d) ((ru b).right d) ((rv b).left f) ((rv b).right f) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact ybPhiZ_eq_sum x ry ry₁ (rz.left a) (ru b) (rv b)
  rw [hLHS_G4, sum_four_leg_reassoc (ybCore x ry ry₁ (rz.left a)) w rw ru rv
    (fun b f ↦ ℛ k ((rv b).left f))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ybVMidQ_apply, comul3Lift_eq_sum_left (ybQ3Of x ry ry₁ (rz.left a) 1 1 1 (rw.left b)) (rv b)
    (fun f ↦ ℛ k ((rv b).left f))]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [ybCore_apply, ybQ3Of_apply]
  simp only [HopfAlgebra.antipode_one, one_mul, mul_one, mul_assoc]

end YBHelpers


/-- The Yang–Baxter equation `(R_H ⊗ 1)(1 ⊗ R_H)(R_H ⊗ 1) = (1 ⊗ R_H)(R_H ⊗ 1)(1 ⊗ R_H)` for
`hopfAdjointYB` on any Hopf algebra `H`. -/
theorem isYangBaxter_hopfAdjointYB (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    IsYangBaxter (hopfAdjointYB k H) := by
  rw [isYangBaxter_iff]
  apply ext3
  intro x y z
  let ry := ℛ k y
  let ry₁ (i : H × H) := ℛ k (ry.left i)
  let rz := ℛ k z
  let rz₁ (a : H × H) := ℛ k (rz.left a)
  let rz₁₂ (a : H × H) (c : H × H) := ℛ k ((rz₁ a).right c)
  let rz₂ (a : H × H) := ℛ k (rz.right a)
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul]
  have hLHS :
      leg12 (hopfAdjointYB k H)
        (leg23 (hopfAdjointYB k H) (hopfAdjointYB k H (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index, ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
        ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
        ((rz₁ a).left c ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * (ry₁ i).left j * (rz₁₂ a c).right d)) ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₂ a).left b) *
            (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * (rz₂ a).right b) := by
    rw [hopfAdjointYB_tmul_repr_left x y ry ry₁]
    simp only [TensorProduct.sum_tmul, map_sum, leg23_tmul]
    have h2 :
        (∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index,
          leg12 (hopfAdjointYB k H)
            ((TensorProduct.assoc k H H H).symm ((ry₁ i).left j ⊗ₜ[k]
              hopfAdjointYB k H
                ((HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) ⊗ₜ[k] z)))) =
        ∑ i ∈ ry.index, ∑ j ∈ (ry₁ i).index, ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index,
          hopfAdjointYB k H ((ry₁ i).left j ⊗ₜ[k] rz.left a) ⊗ₜ[k]
            (HopfAlgebra.antipode k ((rz₂ a).left b) *
              (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i) * (rz₂ a).right b) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hopfAdjointYB_tmul_repr _ z rz rz₂, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum, map_sum]
      simp
    rw [h2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hopfAdjointYB_tmul_repr _ (rz.left a) (rz₁ a) (rz₁₂ a)]
    simp [TensorProduct.sum_tmul]
  rw [hLHS]
  have hRHS12 :
      leg12 (hopfAdjointYB k H)
        ((TensorProduct.assoc k H H H).symm (x ⊗ₜ[k] hopfAdjointYB k H (y ⊗ₜ[k] z))) =
      ∑ a ∈ rz.index, ∑ b ∈ (rz₂ a).index, ∑ c ∈ (rz₁ a).index, ∑ d ∈ (rz₁₂ a c).index,
        ((rz₁ a).left c ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₁₂ a c).left d) * x * (rz₁₂ a c).right d)) ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rz₂ a).left b) * y * (rz₂ a).right b) := by
    rw [hopfAdjointYB_tmul_repr y z rz rz₂, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [TensorProduct.assoc_symm_tmul, leg12_tmul,
      hopfAdjointYB_tmul_repr x (rz.left a) (rz₁ a) (rz₁₂ a)]
    simp [TensorProduct.sum_tmul]
  rw [hRHS12]
  simp only [map_sum]
  exact isYangBaxter_hopfAdjointYB_aux x y z ry ry₁ rz rz₁ rz₁₂ rz₂

/-- The inverse of `hopfAdjointYB` given a linear inverse `SInv` of `HopfAlgebra.antipode k`:
`R_H⁻¹(x ⊗ y) = (x⁽³⁾ * y * S⁻¹(x⁽²⁾)) ⊗ x⁽¹⁾`. -/
def hopfAdjointYBInv (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) : T2 k H →ₗ[k] T2 k H :=
  TensorProduct.lift
    ({ toFun := fun y ↦
        (TensorProduct.comm k H H).toLinearMap ∘ₗ
          (TensorProduct.lift
            (LinearMap.mk₂ k (fun u v ↦ v * y * SInv u)
              (fun u₁ u₂ v ↦ by simp [map_add, mul_add])
              (fun r u v ↦ by simp [map_smul])
              (fun u v₁ v₂ ↦ by simp [add_mul])
              (fun r u v ↦ by simp))).lTensor H ∘ₗ
            (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul
       map_add' := fun y₁ y₂ ↦ by
         ext x
         simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply]
         induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
         | tmul x₁ x₂ =>
           simp only [LinearMap.lTensor_tmul]
           induction Coalgebra.comul (R := k) x₂ using TensorProduct.inductionOn with
           | tmul x₂₁ x₂₂ => simp [mul_add, add_mul, TensorProduct.add_tmul]
           | add a b ha hb =>
             simp only [map_add, TensorProduct.tmul_add, ha, hb]; exact add_add_add_comm _ _ _ _
         | add a b ha hb => simp only [map_add, ha, hb]; exact add_add_add_comm _ _ _ _
       map_smul' := fun r y ↦ by
         ext x
         simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
         induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
         | tmul x₁ x₂ =>
           simp only [LinearMap.lTensor_tmul]
           induction Coalgebra.comul (R := k) x₂ using TensorProduct.inductionOn with
           | tmul x₂₁ x₂₂ => simp
           | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, smul_add, ha, hb]
         | add a b ha hb => simp only [map_add, smul_add, ha, hb] } : H →ₗ[k] H →ₗ[k] T2 k H).flip

@[simp]
theorem hopfAdjointYBInv_tmul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (x y : H) :
    hopfAdjointYBInv k H SInv (x ⊗ₜ[k] y) =
      (TensorProduct.comm k H H).toLinearMap
        (((TensorProduct.lift
          (LinearMap.mk₂ k (fun u v ↦ v * y * SInv u)
            (fun u₁ u₂ v ↦ by simp [map_add, mul_add])
            (fun r u v ↦ by simp [map_smul])
            (fun u v₁ v₂ ↦ by simp [add_mul])
            (fun r u v ↦ by simp))).lTensor H)
          ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul x))) :=
  rfl

private theorem hopfAdjointYBInv_tmul_repr {k H ι : Type*} {κ : ι → Type*}
    [CommRing k] [Ring H] [HopfAlgebra k H] (SInv : H →ₗ[k] H) (x y : H)
    (rx : Coalgebra.Repr k x ι) (rx₂ : ∀ i, Coalgebra.Repr k (rx.right i) (κ i)) :
    hopfAdjointYBInv k H SInv (x ⊗ₜ[k] y) =
      ∑ i ∈ rx.index, ∑ j ∈ (rx₂ i).index,
        ((rx₂ i).right j * y * SInv ((rx₂ i).left j)) ⊗ₜ[k] rx.left i := by
  rw [hopfAdjointYBInv_tmul, ← rx.eq]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (rx₂ i).eq]
  simp [TensorProduct.sum_tmul]

private theorem hopfAdjointYBInv_tmul_repr_left {k H ι : Type*} {κ : ι → Type*}
    [CommRing k] [Ring H] [HopfAlgebra k H] (SInv : H →ₗ[k] H) (x y : H)
    (rx : Coalgebra.Repr k x ι) (rx₁ : ∀ i, Coalgebra.Repr k (rx.left i) (κ i)) :
    hopfAdjointYBInv k H SInv (x ⊗ₜ[k] y) =
      ∑ i ∈ rx.index, ∑ j ∈ (rx₁ i).index,
        (rx.right i * y * SInv ((rx₁ i).right j)) ⊗ₜ[k] (rx₁ i).left j := by
  have hco := Coalgebra.sum_tmul_tmul_eq rx rx₁ (fun i ↦ ℛ k (rx.right i))
  rw [hopfAdjointYBInv_tmul_repr SInv x y rx (fun i ↦ ℛ k (rx.right i))]
  let ψ : (H ⊗[k] (H ⊗[k] H)) →ₗ[k] T2 k H :=
    (TensorProduct.comm k H H).toLinearMap ∘ₗ
      (TensorProduct.lift
        (LinearMap.mk₂ k (fun u v ↦ v * y * SInv u)
          (fun _ _ _ ↦ by simp [map_add, mul_add])
          (fun _ _ _ ↦ by simp [map_smul])
          (fun _ _ _ ↦ by simp [add_mul])
          (fun _ _ _ ↦ by simp))).lTensor H
  simpa only [map_sum, ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul] using (congr_arg ψ hco).symm

private def invInnerL (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
  mkTrilinear (fun mid m₁ m₂ ↦ m₁ ⊗ₜ[k] (HopfAlgebra.antipode k m₂ * mid))
    (fun _ _ _ _ ↦ by simp only [mul_add, TensorProduct.tmul_add])
    (fun _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    (fun _ _ _ _ ↦ by simp only [TensorProduct.add_tmul])
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by simp only [map_add, add_mul, TensorProduct.tmul_add])
    (fun _ _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul])

@[simp]
private theorem invInnerL_apply (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (mid m₁ m₂ : H) :
    invInnerL k H mid m₁ m₂ = m₁ ⊗ₜ[k] (HopfAlgebra.antipode k m₂ * mid) := rfl

private def invV3 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (u : H) : H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
  mkTrilinear (fun p₁ p₂ p₃ ↦ comulLift₂ (invInnerL k H) (u * SInv p₃ * p₂) p₁)
    (fun _ _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ _ ↦ by simp only [mul_add, map_add, LinearMap.add_apply])
    (fun _ _ _ _ ↦ by simp only [Algebra.mul_smul_comm, map_smul, LinearMap.smul_apply])
    (fun _ _ _ _ ↦ by simp only [map_add, mul_add, add_mul, LinearMap.add_apply])
    (fun _ _ _ _ ↦ by
      simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, LinearMap.smul_apply])

@[simp]
private theorem invV3_apply (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (u p₁ p₂ p₃ : H) :
    invV3 k H SInv u p₁ p₂ p₃ = comulLift (invInnerL k H (u * SInv p₃ * p₂)) p₁ := rfl

theorem hopfAdjointYB_comp_inv (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) :
    hopfAdjointYB k H ∘ₗ hopfAdjointYBInv k H SInv = LinearMap.id := by
  apply ext2
  intro x y
  let rx := ℛ k x
  let rx₁ (i : H × H) := ℛ k (rx.left i)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
  rw [hopfAdjointYBInv_tmul_repr_left SInv x y rx rx₁]
  simp only [map_sum]
  have hinner : ∀ i ∈ rx.index,
      (∑ j ∈ (rx₁ i).index,
        hopfAdjointYB k H
          ((rx.right i * y * SInv ((rx₁ i).right j)) ⊗ₜ[k] (rx₁ i).left j)) =
      ∑ j ∈ (rx₁ i).index,
        (rx₁ i).left j ⊗ₜ[k]
          (HopfAlgebra.antipode k ((rx₁ i).right j) * (rx.right i * y)) := by
    intro i _
    let rw₁ (j : H × H) := ℛ k ((rx₁ i).left j)
    let rw₂ (j : H × H) := ℛ k ((rx₁ i).right j)
    have hL :
        (∑ j ∈ (rx₁ i).index,
          hopfAdjointYB k H
            ((rx.right i * y * SInv ((rx₁ i).right j)) ⊗ₜ[k] (rx₁ i).left j)) =
        ∑ j ∈ (rx₁ i).index, ∑ l ∈ (rw₁ j).index,
          invV3 k H SInv (rx.right i * y) ((rw₁ j).left l) ((rw₁ j).right l)
            ((rx₁ i).right j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hopfAdjointYB_tmul_repr_left _ ((rx₁ i).left j) (rw₁ j)
        (fun l ↦ ℛ k ((rw₁ j).left l))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [invV3_apply, comulLift_eq_sum _ (ℛ k ((rw₁ j).left l))]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [invInnerL_apply, mul_assoc]
    rw [hL, sum_trilinear_coassoc (invV3 k H SInv (rx.right i * y)) (rx.left i) (rx₁ i) rw₁ rw₂]
    have hR :
        (∑ j ∈ (rx₁ i).index, ∑ l ∈ (rw₂ j).index,
          invV3 k H SInv (rx.right i * y) ((rx₁ i).left j) ((rw₂ j).left l)
            ((rw₂ j).right l)) =
        ∑ j ∈ (rx₁ i).index,
          Coalgebra.counit (R := k) ((rx₁ i).right j) •
            comulLift (invInnerL k H (rx.right i * y)) ((rx₁ i).left j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum :
          (∑ l ∈ (rw₂ j).index, SInv ((rw₂ j).right l) * (rw₂ j).left l) =
            Coalgebra.counit (R := k) ((rx₁ i).right j) • (1 : H) := by
        simpa only [← (rw₂ j).eq, map_sum, TensorProduct.lift.tmul, betaSInvMul_apply]
          using lift_betaSInvMul k H SInv hSR hSL ((rx₁ i).right j)
      let ψ : H →ₗ[k] T2 k H :=
        (comulLift₂ (invInnerL k H)).flip ((rx₁ i).left j) ∘ₗ
          LinearMap.mulLeft k (rx.right i * y)
      have hterm : ∀ l ∈ (rw₂ j).index,
          invV3 k H SInv (rx.right i * y) ((rx₁ i).left j) ((rw₂ j).left l)
            ((rw₂ j).right l) =
            ψ (SInv ((rw₂ j).right l) * (rw₂ j).left l) := fun _ _ ↦ by
        simp only [invV3_apply, ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
          LinearMap.mulLeft_apply, comulLift₂_apply, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← map_sum, hsum, map_smul]
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        LinearMap.mulLeft_apply, mul_one, comulLift₂_apply]
    rw [hR]
    let Ψ : H →ₗ[k] T2 k H := comulLift (invInnerL k H (rx.right i * y))
    change (∑ j ∈ (rx₁ i).index,
      Coalgebra.counit (R := k) ((rx₁ i).right j) • Ψ ((rx₁ i).left j)) = _
    rw [sum_counit_smul_right Ψ (rx.left i) (rx₁ i)]
    exact comulLift_eq_sum (invInnerL k H (rx.right i * y)) (rx₁ i)
  rw [Finset.sum_congr rfl hinner]
  let H2 : H →ₗ[k] H →ₗ[k] T2 k H :=
    LinearMap.mk₂ k (fun a m ↦ a ⊗ₜ[k] (m * y))
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [add_mul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
  have hc := sum_contract_23 (betaSMul k H) (lift_betaSMul k H) H2 x rx rx₁
  simpa only [H2, LinearMap.mk₂_apply, betaSMul_apply, one_mul, mul_assoc] using hc

private def invInnerR (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) : H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
  mkTrilinear (fun mid m₁ m₂ ↦ (mid * SInv m₂) ⊗ₜ[k] m₁)
    (fun _ _ _ _ ↦ by simp only [add_mul, TensorProduct.add_tmul])
    (fun _ _ _ _ ↦ by rw [Algebra.smul_mul_assoc]; rfl)
    (fun _ _ _ _ ↦ by simp only [TensorProduct.tmul_add])
    (fun _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    (fun _ _ _ _ ↦ by simp only [map_add, mul_add, TensorProduct.add_tmul])
    (fun _ _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm]; rfl)

@[simp]
private theorem invInnerR_apply (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (mid m₁ m₂ : H) :
    invInnerR k H SInv mid m₁ m₂ = (mid * SInv m₂) ⊗ₜ[k] m₁ := rfl

private def invW3 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (x u : H) : H →ₗ[k] H →ₗ[k] H →ₗ[k] T2 k H :=
  mkTrilinear
    (fun p₁ p₂ p₃ ↦ comulLift₂ (invInnerR k H SInv) (p₂ * HopfAlgebra.antipode k p₃ * x * u) p₁)
    (fun _ _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ _ ↦ by simp only [add_mul, map_add, LinearMap.add_apply])
    (fun _ _ _ _ ↦ by simp only [Algebra.smul_mul_assoc, map_smul, LinearMap.smul_apply])
    (fun _ _ _ _ ↦ by simp only [map_add, mul_add, add_mul, LinearMap.add_apply])
    (fun _ _ _ _ ↦ by
      simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, LinearMap.smul_apply])

@[simp]
private theorem invW3_apply (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (x u p₁ p₂ p₃ : H) :
    invW3 k H SInv x u p₁ p₂ p₃ =
      comulLift (invInnerR k H SInv (p₂ * HopfAlgebra.antipode k p₃ * x * u)) p₁ := rfl

theorem hopfAdjointYBInv_comp (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) :
    hopfAdjointYBInv k H SInv ∘ₗ hopfAdjointYB k H = LinearMap.id := by
  apply ext2
  intro x y
  let ry := ℛ k y
  let ry₁ (i : H × H) := ℛ k (ry.left i)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
  rw [hopfAdjointYB_tmul_repr_left x y ry ry₁]
  simp only [map_sum]
  have hinner : ∀ i ∈ ry.index,
      (∑ j ∈ (ry₁ i).index,
        hopfAdjointYBInv k H SInv
          ((ry₁ i).left j ⊗ₜ[k]
            (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i))) =
      ∑ j ∈ (ry₁ i).index,
        (x * (ry.right i * SInv ((ry₁ i).right j))) ⊗ₜ[k] (ry₁ i).left j := by
    intro i _
    let rw₁ (j : H × H) := ℛ k ((ry₁ i).left j)
    let rw₂ (j : H × H) := ℛ k ((ry₁ i).right j)
    have hL :
        (∑ j ∈ (ry₁ i).index,
          hopfAdjointYBInv k H SInv
            ((ry₁ i).left j ⊗ₜ[k]
              (HopfAlgebra.antipode k ((ry₁ i).right j) * x * ry.right i))) =
        ∑ j ∈ (ry₁ i).index, ∑ l ∈ (rw₁ j).index,
          invW3 k H SInv x (ry.right i) ((rw₁ j).left l) ((rw₁ j).right l)
            ((ry₁ i).right j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hopfAdjointYBInv_tmul_repr_left SInv ((ry₁ i).left j) _ (rw₁ j)
        (fun l ↦ ℛ k ((rw₁ j).left l))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [invW3_apply, comulLift_eq_sum _ (ℛ k ((rw₁ j).left l))]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [invInnerR_apply, mul_assoc]
    rw [hL, sum_trilinear_coassoc (invW3 k H SInv x (ry.right i)) (ry.left i) (ry₁ i) rw₁ rw₂]
    have hR :
        (∑ j ∈ (ry₁ i).index, ∑ l ∈ (rw₂ j).index,
          invW3 k H SInv x (ry.right i) ((ry₁ i).left j) ((rw₂ j).left l)
            ((rw₂ j).right l)) =
        ∑ j ∈ (ry₁ i).index,
          Coalgebra.counit (R := k) ((ry₁ i).right j) •
            comulLift (invInnerR k H SInv (x * ry.right i)) ((ry₁ i).left j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum :
          (∑ l ∈ (rw₂ j).index,
            (rw₂ j).left l * HopfAlgebra.antipode k ((rw₂ j).right l)) =
            Coalgebra.counit (R := k) ((ry₁ i).right j) • (1 : H) := by
        simpa only [← (rw₂ j).eq, map_sum, TensorProduct.lift.tmul, betaMulS_apply]
          using lift_betaMulS k H ((ry₁ i).right j)
      let ψ : H →ₗ[k] T2 k H :=
        (comulLift₂ (invInnerR k H SInv)).flip ((ry₁ i).left j) ∘ₗ
          LinearMap.mulRight k (x * ry.right i)
      have hterm : ∀ l ∈ (rw₂ j).index,
          invW3 k H SInv x (ry.right i) ((ry₁ i).left j) ((rw₂ j).left l)
            ((rw₂ j).right l) =
            ψ ((rw₂ j).left l * HopfAlgebra.antipode k ((rw₂ j).right l)) := fun _ _ ↦ by
        simp only [invW3_apply, ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
          LinearMap.mulRight_apply, comulLift₂_apply, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← map_sum, hsum, map_smul]
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        LinearMap.mulRight_apply, one_mul, comulLift₂_apply]
    rw [hR]
    let Ψ : H →ₗ[k] T2 k H := comulLift (invInnerR k H SInv (x * ry.right i))
    change (∑ j ∈ (ry₁ i).index,
      Coalgebra.counit (R := k) ((ry₁ i).right j) • Ψ ((ry₁ i).left j)) = _
    rw [sum_counit_smul_right Ψ (ry.left i) (ry₁ i),
      comulLift_eq_sum (invInnerR k H SInv (x * ry.right i)) (ry₁ i)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [invInnerR_apply, mul_assoc]
  rw [Finset.sum_congr rfl hinner]
  let H2 : H →ₗ[k] H →ₗ[k] T2 k H :=
    LinearMap.mk₂ k (fun a m ↦ (x * m) ⊗ₜ[k] a)
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
  have hc := sum_contract_23 (betaMulSInv k H SInv) (lift_betaMulSInv k H SInv hSR hSL)
    H2 y ry ry₁
  simpa only [H2, LinearMap.mk₂_apply, betaMulSInv_apply, mul_one, mul_assoc] using hc

/-- In a commutative Hopf algebra `H` over `k`, the submodules of left integrals and right
integrals coincide (`TauCeti.leftIntegral k H = TauCeti.rightIntegral k H`, Section 2.2). -/
theorem leftIntegral_eq_rightIntegral_of_comm (k H : Type*)
    [CommRing k] [CommRing H] [HopfAlgebra k H] :
    TauCeti.leftIntegral k H = TauCeti.rightIntegral k H := by
  ext lam
  simp only [TauCeti.mem_leftIntegral_iff, TauCeti.mem_rightIntegral_iff, mul_comm]

/-- Multiplication `LinearMap.mul' k H` on any associative `k`-algebra is associative. -/
theorem isAssociativeMul_mul' (k H : Type*) [CommRing k] [Ring H] [Algebra k H] :
    IsAssociativeMul (LinearMap.mul' k H) := by
  rw [isAssociativeMul_iff]
  apply ext3
  intro x y z
  simp [mul_assoc]

/-- The braided algebra associated with a Hopf algebra `H` whose antipode admits a two-sided
`k`-linear inverse `SInv`. -/
def hopfBraidedAlgebra (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) :
    BraidedAlgebra k H where
  mul := LinearMap.mul' k H
  yb := hopfAdjointYB k H
  ybInv := hopfAdjointYBInv k H SInv
  yb_comp_ybInv := hopfAdjointYB_comp_inv k H SInv hSR hSL
  ybInv_comp_yb := hopfAdjointYBInv_comp k H SInv hSR hSL
  mul_assoc := isAssociativeMul_mul' k H
  yb_eq := isYangBaxter_hopfAdjointYB k H
  yi_cond := isYICond_hopfAdjointYB k H
  iy_cond := isIYCond_hopfAdjointYB k H

@[simp]
theorem hopfBraidedAlgebra_mul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) :
    (hopfBraidedAlgebra k H SInv hSR hSL).mul = LinearMap.mul' k H := rfl

@[simp]
theorem hopfBraidedAlgebra_yb (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) :
    (hopfBraidedAlgebra k H SInv hSR hSL).yb = hopfAdjointYB k H := rfl

/-- Braided algebra structure on any Hopf algebra `H` with bijective antipode (Lemma 2.6). -/
noncomputable def hopfBraidedAlgebraOfBijectiveAntipode (k H : Type*)
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H → H)) :
    BraidedAlgebra k H :=
  let e := LinearEquiv.ofBijective (HopfAlgebra.antipode k (A := H)) hS
  hopfBraidedAlgebra k H e.symm.toLinearMap
    (by ext x; exact e.apply_symm_apply x)
    (by ext x; exact e.symm_apply_apply x)

@[simp]
theorem hopfBraidedAlgebraOfBijectiveAntipode_mul (k H : Type*)
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H → H)) :
    (hopfBraidedAlgebraOfBijectiveAntipode k H hS).mul = LinearMap.mul' k H := rfl

@[simp]
theorem hopfBraidedAlgebraOfBijectiveAntipode_yb (k H : Type*)
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H → H)) :
    (hopfBraidedAlgebraOfBijectiveAntipode k H hS).yb = hopfAdjointYB k H := rfl

/-- Braided algebra structure on any Hopf algebra `H` whose adjoint Yang–Baxter map `hopfAdjointYB`
is bijective (Lemma 2.6). -/
noncomputable def hopfBraidedAlgebraOfBijectiveYB (k H : Type*)
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (hR : Function.Bijective (hopfAdjointYB k H)) :
    BraidedAlgebra k H :=
  let e := LinearEquiv.ofBijective (hopfAdjointYB k H) hR
  { mul := LinearMap.mul' k H
    yb := hopfAdjointYB k H
    ybInv := e.symm.toLinearMap
    yb_comp_ybInv := by apply ext2; intro x y; exact e.apply_symm_apply (x ⊗ₜ[k] y)
    ybInv_comp_yb := by apply ext2; intro x y; exact e.symm_apply_apply (x ⊗ₜ[k] y)
    mul_assoc := isAssociativeMul_mul' k H
    yb_eq := isYangBaxter_hopfAdjointYB k H
    yi_cond := isYICond_hopfAdjointYB k H
    iy_cond := isIYCond_hopfAdjointYB k H }

@[simp]
theorem hopfBraidedAlgebraOfBijectiveYB_mul (k H : Type*)
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (hR : Function.Bijective (hopfAdjointYB k H)) :
    (hopfBraidedAlgebraOfBijectiveYB k H hR).mul = LinearMap.mul' k H := rfl

@[simp]
theorem hopfBraidedAlgebraOfBijectiveYB_yb (k H : Type*)
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (hR : Function.Bijective (hopfAdjointYB k H)) :
    (hopfBraidedAlgebraOfBijectiveYB k H hR).yb = hopfAdjointYB k H := rfl

/-- Braided algebra structure on any involutory Hopf algebra `H` (`S ∘ₗ S = id`). -/
def hopfBraidedAlgebraOfInvolutory (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (hInv : HopfAlgebra.antipode k (A := H) ∘ₗ HopfAlgebra.antipode k (A := H) = LinearMap.id) :
    BraidedAlgebra k H :=
  hopfBraidedAlgebra k H (HopfAlgebra.antipode k (A := H)) hInv hInv

@[simp]
theorem hopfBraidedAlgebraOfInvolutory_mul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (hInv : HopfAlgebra.antipode k (A := H) ∘ₗ HopfAlgebra.antipode k (A := H) = LinearMap.id) :
    (hopfBraidedAlgebraOfInvolutory k H hInv).mul = LinearMap.mul' k H := rfl

@[simp]
theorem hopfBraidedAlgebraOfInvolutory_yb (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (hInv : HopfAlgebra.antipode k (A := H) ∘ₗ HopfAlgebra.antipode k (A := H) = LinearMap.id) :
    (hopfBraidedAlgebraOfInvolutory k H hInv).yb = hopfAdjointYB k H := rfl

private theorem antipode_comp_antipode_of_sum_right_mul {k H : Type*}
    [CommRing k] [Ring H] [HopfAlgebra k H]
    (h : ∀ x : H,
      (∑ i ∈ (ℛ k x).index, HopfAlgebra.antipode k ((ℛ k x).right i) * (ℛ k x).left i) =
        Coalgebra.counit (R := k) x • (1 : H)) :
    HopfAlgebra.antipode k (A := H) ∘ₗ HopfAlgebra.antipode k (A := H) = LinearMap.id := by
  ext a
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
  let S : H →ₗ[k] H := HopfAlgebra.antipode k (A := H)
  let γ : H →ₗ[k] H →ₗ[k] H :=
    LinearMap.mk₂ k (fun u v ↦ S u * S (S v))
      (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp [map_smul])
  have hγ : ∀ x : H, TensorProduct.lift γ (Coalgebra.comul x) =
      Coalgebra.counit (R := k) x • (1 : H) := by
    intro x
    rw [← (ℛ k x).eq, map_sum]
    have hS : (∑ i ∈ (ℛ k x).index, TensorProduct.lift γ ((ℛ k x).left i ⊗ₜ[k] (ℛ k x).right i)) =
        S (∑ i ∈ (ℛ k x).index, S ((ℛ k x).right i) * (ℛ k x).left i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [γ, S, HopfAlgebra.antipode_mul_antidistrib]
    rw [hS, h x, map_smul, show S 1 = 1 from HopfAlgebra.antipode_one]
  let F23 : H →ₗ[k] H →ₗ[k] H :=
    LinearMap.mk₂ k (· * ·) (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)
  have hR := sum_contract_23 γ hγ F23 a (ℛ k a) (fun i ↦ ℛ k ((ℛ k a).left i))
  have hL :
      (∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
        F23 ((ℛ k ((ℛ k a).left i)).left j)
          (γ ((ℛ k ((ℛ k a).left i)).right j) ((ℛ k a).right i))) = S (S a) := by
    have hinner : ∀ i ∈ (ℛ k a).index,
        (∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
          F23 ((ℛ k ((ℛ k a).left i)).left j)
            (γ ((ℛ k ((ℛ k a).left i)).right j) ((ℛ k a).right i))) =
          Coalgebra.counit (R := k) ((ℛ k a).left i) • S (S ((ℛ k a).right i)) := by
      intro i _
      have heq : ∀ j ∈ (ℛ k ((ℛ k a).left i)).index,
          F23 ((ℛ k ((ℛ k a).left i)).left j)
            (γ ((ℛ k ((ℛ k a).left i)).right j) ((ℛ k a).right i)) =
          (((ℛ k ((ℛ k a).left i)).left j) * S ((ℛ k ((ℛ k a).left i)).right j)) *
            S (S ((ℛ k a).right i)) := fun _ _ ↦ by simp [F23, γ, mul_assoc]
      rw [Finset.sum_congr rfl heq, ← Finset.sum_mul,
        HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k ((ℛ k a).left i)), smul_mul_assoc, one_mul]
    rw [Finset.sum_congr rfl hinner]
    exact sum_counit_smul_left (S ∘ₗ S) a (ℛ k a)
  simpa only [F23, LinearMap.mk₂_apply, mul_one, S] using hL.symm.trans hR

/-- In any commutative Hopf algebra, the antipode is involutory: `S ∘ₗ S = id`. -/
theorem antipode_comp_antipode_of_comm (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    HopfAlgebra.antipode k (A := H) ∘ₗ HopfAlgebra.antipode k (A := H) = LinearMap.id := by
  ext x
  exact TauCeti.HopfAlgebra.antipode_antipode x

/-- Braided algebra structure on any commutative Hopf algebra `H`. -/
def hopfBraidedAlgebraOfComm (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    BraidedAlgebra k H :=
  hopfBraidedAlgebraOfInvolutory k H (antipode_comp_antipode_of_comm k H)

@[simp]
theorem hopfBraidedAlgebraOfComm_mul (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (hopfBraidedAlgebraOfComm k H).mul = LinearMap.mul' k H := rfl

@[simp]
theorem hopfBraidedAlgebraOfComm_yb (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (hopfBraidedAlgebraOfComm k H).yb = hopfAdjointYB k H := rfl

/-- In any cocommutative Hopf algebra, the antipode is involutory: `S ∘ₗ S = id`. -/
theorem antipode_comp_antipode_of_cocomm (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] :
    HopfAlgebra.antipode k (A := H) ∘ₗ HopfAlgebra.antipode k (A := H) = LinearMap.id := by
  have hcocomm : (TensorProduct.comm k H H).toLinearMap ∘ₗ Coalgebra.comul = Coalgebra.comul := by
    ext x; simp
  refine antipode_comp_antipode_of_sum_right_mul fun x ↦ ?_
  have h0 := HopfAlgebra.sum_antipode_mul_eq_smul (reprComm hcocomm (ℛ k x))
  simpa only [reprComm_index, reprComm_left, reprComm_right] using h0

/-- Braided algebra structure on any cocommutative Hopf algebra `H`. -/
def hopfBraidedAlgebraOfCocomm (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] :
    BraidedAlgebra k H :=
  hopfBraidedAlgebraOfInvolutory k H (antipode_comp_antipode_of_cocomm k H)

@[simp]
theorem hopfBraidedAlgebraOfCocomm_mul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] :
    (hopfBraidedAlgebraOfCocomm k H).mul = LinearMap.mul' k H := rfl

@[simp]
theorem hopfBraidedAlgebraOfCocomm_yb (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] :
    (hopfBraidedAlgebraOfCocomm k H).yb = hopfAdjointYB k H := rfl

/-- Braided algebra structure on the group algebra `MonoidAlgebra k G` of any group `G`. -/
noncomputable def groupAlgebraBraidedAlgebra (k G : Type*) [CommRing k] [Group G] :
    BraidedAlgebra k (MonoidAlgebra k G) :=
  hopfBraidedAlgebraOfCocomm k (MonoidAlgebra k G)

@[simp]
theorem groupAlgebraBraidedAlgebra_mul (k G : Type*) [CommRing k] [Group G] :
    (groupAlgebraBraidedAlgebra k G).mul = LinearMap.mul' k (MonoidAlgebra k G) := rfl

@[simp]
theorem groupAlgebraBraidedAlgebra_yb (k G : Type*) [CommRing k] [Group G] :
    (groupAlgebraBraidedAlgebra k G).yb = hopfAdjointYB k (MonoidAlgebra k G) := rfl

/-- On a group algebra `MonoidAlgebra k G`, `hopfAdjointYB` acts on group basis elements by
right conjugation `x ⊗ y ↦ y ⊗ (y⁻¹ * x * y)` (Section 2.3, line 443). -/
theorem hopfAdjointYB_monoidAlgebra_single (k G : Type*) [CommRing k] [Group G] (x y : G) :
    hopfAdjointYB k (MonoidAlgebra k G)
        (MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single y (1 : k)) =
      MonoidAlgebra.single y (1 : k) ⊗ₜ[k] MonoidAlgebra.single (y⁻¹ * x * y) (1 : k) := by
  simp [hopfAdjointYB_tmul, MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single]

/-- Non-degeneracy witness for `hopfBraidedAlgebra`: on the non-commutative, non-cocommutative
group algebra `MonoidAlgebra k (Equiv.Perm (Fin 3))`, the multiplication is non-zero and
`hopfAdjointYB` is neither the identity nor the tensor flip. -/
theorem exists_nontrivial_hopfBraidedAlgebra (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ A : BraidedAlgebra k (MonoidAlgebra k (Equiv.Perm (Fin 3))),
      A.mul ≠ 0 ∧ A.yb ≠ LinearMap.id ∧ A.yb ≠ (TensorProduct.comm k _ _).toLinearMap := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let cMap := TensorProduct.map
    (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := Equiv.Perm (Fin 3))).toLinearMap
    (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := Equiv.Perm (Fin 3))).toLinearMap
  refine ⟨groupAlgebraBraidedAlgebra k (Equiv.Perm (Fin 3)), ?_, ?_, ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h
      (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : k))
    simp only [groupAlgebraBraidedAlgebra_mul, LinearMap.mul'_apply, LinearMap.zero_apply,
      MonoidAlgebra.single_mul_single, mul_one] at h1
    have h2 := congr_arg (fun f : MonoidAlgebra k (Equiv.Perm (Fin 3)) ↦ f.coeff 1) h1
    simp at h2
  · intro h
    have h1 := congr_arg cMap (LinearMap.congr_fun h
      (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single σ (1 : k)))
    simp only [groupAlgebraBraidedAlgebra_yb, LinearMap.id_apply,
      hopfAdjointYB_monoidAlgebra_single, mul_one, inv_mul_cancel, cMap,
      TensorProduct.map_tmul] at h1
    change (MonoidAlgebra.single σ (1 : k)).coeff ⊗ₜ[k]
        (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : k)).coeff =
      (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : k)).coeff ⊗ₜ[k]
        (MonoidAlgebra.single σ (1 : k)).coeff at h1
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at h1
    have h3 : (σ : Equiv.Perm (Fin 3)) 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      congr_arg (fun p : Equiv.Perm (Fin 3) ↦ p 0) (single_tmul_single_inj h1).1
    have h4 : σ 0 = (1 : Fin 3) := by decide
    have h5 : (1 : Equiv.Perm (Fin 3)) 0 = (0 : Fin 3) := by decide
    rw [h4, h5] at h3
    exact absurd h3 (by decide)
  · intro h
    have h1 := congr_arg cMap (LinearMap.congr_fun h
      (MonoidAlgebra.single σ (1 : k) ⊗ₜ[k] MonoidAlgebra.single τ (1 : k)))
    simp only [groupAlgebraBraidedAlgebra_yb, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      hopfAdjointYB_monoidAlgebra_single, cMap, TensorProduct.map_tmul] at h1
    change (MonoidAlgebra.single τ (1 : k)).coeff ⊗ₜ[k]
        (MonoidAlgebra.single (τ⁻¹ * σ * τ) (1 : k)).coeff =
      (MonoidAlgebra.single τ (1 : k)).coeff ⊗ₜ[k]
        (MonoidAlgebra.single σ (1 : k)).coeff at h1
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at h1
    have h4 : (τ⁻¹ * σ * τ) 1 = σ 1 :=
      congr_arg (fun p : Equiv.Perm (Fin 3) ↦ p 1) (single_tmul_single_inj h1).2
    have h5 : (τ⁻¹ * σ * τ) 1 = (2 : Fin 3) := by decide
    have h6 : σ 1 = (0 : Fin 3) := by decide
    rw [h5, h6] at h4
    exact absurd h4 (by decide)

end HopfBraidedAlgebra

end Papers.arxiv_2305_04173
