module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v3, https://arxiv.org/abs/2305.04173v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Hopf Algebra Cohomology Setup

This module formalizes the degree-2 Hopf algebra cohomology setup from Section 5 of
Masahico Saito and Emanuele Zappala, *Yang-Baxter Hochschild Cohomology*
(`arXiv:2305.04173v3`), over a commutative ring `k` and a `k`-Hopf algebra `H`, under standard
Lean axioms.

## Main declarations

* `HopfTwoCochain`: the `k`-module of Hopf algebra 2-cochains `(ξ, ζ)` with
  `ξ : H ⊗[k] H →ₗ[k] H` and `ζ : H →ₗ[k] H ⊗[k] H`.
* `IsAlgTwoCocycle`, `IsCoalgTwoCocycle`, `IsBialgTwoCocycleCompat`: the algebra, coalgebra,
  and bialgebra compatibility 2-cocycle conditions.
* `IsHopfTwoCocycle`, `IsNormalizedHopfTwoCocycle`: Hopf 2-cocycles and normalized Hopf
  2-cocycles.
* `antipodeDeformDeriv`: the degree-1 antipode deformation map `S' : H →ₗ[k] H`.
* `antipodeDeformDeriv_right_eq_zero`, `antipodeDeformDeriv_left_eq_zero`,
  `IsNormalizedHopfTwoCocycle.antipode_deform_eq`, `eq_antipodeDeformDeriv_of_right`,
  `eq_antipodeDeformDeriv_of_left`: the infinitesimal antipode deformation identities and
  uniqueness of `S'`.
* `hopfCoboundary1`, `isHopfTwoCocycle_hopfCoboundary1`, `antipodeDeformDeriv_hopfCoboundary1`:
  the 1-coboundary differential into Hopf 2-cochains, proof that every 1-coboundary is a Hopf
  2-cocycle, and identification `S' = f ∘ S - S ∘ f` on normalized 1-coboundaries.
* `hopfTwoCocycles`, `hopfTwoCoboundaries`, `normalizedHopfTwoCocycles`,
  `normalizedHopfTwoCoboundaries`, `NormalizedHopfH2`: the 2-cocycle and 1-coboundary
  submodules and the normalized second Hopf cohomology group `Ĥ²_Hf(H, H)`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 5:
  - Hopf algebra 2-cochains $C^2_{\mathrm{Hf}}(H,H)$ and 2-cocycle equations:
    `HopfTwoCochain`, `IsAlgTwoCocycle`, `IsCoalgTwoCocycle`, `IsBialgTwoCocycleCompat`,
    `IsHopfTwoCocycle`
  - Normalized Hopf algebra 2-cocycles $\hat{Z}^2_{\mathrm{Hf}}(H,H)$:
    `IsNormalizedHopfTwoCocycle`, `normalizedHopfTwoCocycles`
  - Infinitesimal antipode deformation $S'$, symmetry identities, and
    uniqueness: `antipodeDeformDeriv`, `antipode_xi_symm`, `antipode_zeta_symm`,
    `antipodeDeformDeriv_eq_left`, `antipodeDeformDeriv_right_eq_zero`,
    `antipodeDeformDeriv_left_eq_zero`, `IsNormalizedHopfTwoCocycle.antipode_deform_eq`,
    `eq_antipodeDeformDeriv_of_right`, `eq_antipodeDeformDeriv_of_left`
  - Normalized second Hopf algebra cohomology $\hat{H}^2_{\mathrm{Hf}}(H,H)$ and antipode
    deformation on coboundaries: `hopfCoboundary1`, `isHopfTwoCocycle_hopfCoboundary1`,
    `antipodeDeformDeriv_hopfCoboundary1`, `normalizedHopfTwoCoboundaries`, `NormalizedHopfH2`

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section Cochains

/-- A Hopf algebra 2-cochain over `k` with coefficients in a Hopf algebra `H` consists of an
algebra 2-cochain `xi : H ⊗[k] H →ₗ[k] H` and a coalgebra 2-cochain `zeta : H →ₗ[k] H ⊗[k] H`. -/
@[ext]
structure HopfTwoCochain (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] where
  /-- The multiplication 2-cochain component `ξ : H ⊗[k] H →ₗ[k] H`. -/
  xi : H ⊗[k] H →ₗ[k] H
  /-- The comultiplication 2-cochain component `ζ : H →ₗ[k] H ⊗[k] H`. -/
  zeta : H →ₗ[k] H ⊗[k] H

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

namespace HopfTwoCochain

instance : Zero (HopfTwoCochain k H) := ⟨⟨0, 0⟩⟩
instance : Add (HopfTwoCochain k H) := ⟨fun c d ↦ ⟨c.xi + d.xi, c.zeta + d.zeta⟩⟩
instance : Neg (HopfTwoCochain k H) := ⟨fun c ↦ ⟨-c.xi, -c.zeta⟩⟩
instance : Sub (HopfTwoCochain k H) := ⟨fun c d ↦ ⟨c.xi - d.xi, c.zeta - d.zeta⟩⟩
instance : SMul ℕ (HopfTwoCochain k H) := ⟨fun n c ↦ ⟨n • c.xi, n • c.zeta⟩⟩
instance : SMul ℤ (HopfTwoCochain k H) := ⟨fun z c ↦ ⟨z • c.xi, z • c.zeta⟩⟩
instance : SMul k (HopfTwoCochain k H) := ⟨fun r c ↦ ⟨r • c.xi, r • c.zeta⟩⟩

@[simp] theorem zero_xi : (0 : HopfTwoCochain k H).xi = 0 := rfl
@[simp] theorem zero_zeta : (0 : HopfTwoCochain k H).zeta = 0 := rfl
@[simp] theorem add_xi (c d : HopfTwoCochain k H) : (c + d).xi = c.xi + d.xi := rfl
@[simp] theorem add_zeta (c d : HopfTwoCochain k H) : (c + d).zeta = c.zeta + d.zeta := rfl
@[simp] theorem neg_xi (c : HopfTwoCochain k H) : (-c).xi = -c.xi := rfl
@[simp] theorem neg_zeta (c : HopfTwoCochain k H) : (-c).zeta = -c.zeta := rfl
@[simp] theorem sub_xi (c d : HopfTwoCochain k H) : (c - d).xi = c.xi - d.xi := rfl
@[simp] theorem sub_zeta (c d : HopfTwoCochain k H) : (c - d).zeta = c.zeta - d.zeta := rfl
@[simp] theorem nsmul_xi (n : ℕ) (c : HopfTwoCochain k H) : (n • c).xi = n • c.xi := rfl
@[simp] theorem nsmul_zeta (n : ℕ) (c : HopfTwoCochain k H) : (n • c).zeta = n • c.zeta := rfl
@[simp] theorem zsmul_xi (z : ℤ) (c : HopfTwoCochain k H) : (z • c).xi = z • c.xi := rfl
@[simp] theorem zsmul_zeta (z : ℤ) (c : HopfTwoCochain k H) : (z • c).zeta = z • c.zeta := rfl
@[simp] theorem smul_xi (r : k) (c : HopfTwoCochain k H) : (r • c).xi = r • c.xi := rfl
@[simp] theorem smul_zeta (r : k) (c : HopfTwoCochain k H) : (r • c).zeta = r • c.zeta := rfl

instance : AddCommGroup (HopfTwoCochain k H) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [add_zsmul]
  zsmul_neg' n a := by ext <;> simp [negSucc_zsmul]

instance : Module k (HopfTwoCochain k H) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

end HopfTwoCochain

end Cochains

section Cocycles

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The algebra 2-cocycle condition for `ξ : H ⊗[k] H →ₗ[k] H`:
`ξ(x ⊗ y) * z + ξ((x * y) ⊗ z) = x * ξ(y ⊗ z) + ξ(x ⊗ (y * z))`. -/
def IsAlgTwoCocycle (ξ : H ⊗[k] H →ₗ[k] H) : Prop :=
  ∀ x y z : H, ξ (x ⊗ₜ y) * z + ξ ((x * y) ⊗ₜ z) = x * ξ (y ⊗ₜ z) + ξ (x ⊗ₜ (y * z))

/-- The coalgebra 2-cocycle condition for `ζ : H →ₗ[k] H ⊗[k] H`:
`(1 ⊗ ζ) ∘ Δ + (1 ⊗ Δ) ∘ ζ = assoc ∘ ((ζ ⊗ 1) ∘ Δ + (Δ ⊗ 1) ∘ ζ)`. -/
def IsCoalgTwoCocycle (ζ : H →ₗ[k] H ⊗[k] H) : Prop :=
  ζ.lTensor H ∘ₗ Coalgebra.comul + (Coalgebra.comul (R := k)).lTensor H ∘ₗ ζ =
    TensorProduct.assoc k H H H ∘ₗ
      (ζ.rTensor H ∘ₗ Coalgebra.comul + (Coalgebra.comul (R := k)).rTensor H ∘ₗ ζ)

/-- Pointwise characterization of `IsCoalgTwoCocycle`. -/
@[simp]
theorem isCoalgTwoCocycle_iff (ζ : H →ₗ[k] H ⊗[k] H) :
    IsCoalgTwoCocycle ζ ↔
      ∀ x : H,
        ζ.lTensor H (Coalgebra.comul x) + (Coalgebra.comul (R := k)).lTensor H (ζ x) =
          TensorProduct.assoc k H H H
            (ζ.rTensor H (Coalgebra.comul x) +
              (Coalgebra.comul (R := k)).rTensor H (ζ x)) := by
  simp [IsCoalgTwoCocycle, LinearMap.ext_iff]

/-- The bialgebra compatibility condition for a pair `(ξ, ζ)` of 2-cochains:
`Δ(ξ(x ⊗ y)) + ζ(xy) = (μ ⊗ ξ + ξ ⊗ μ)(Δ¹³(x) Δ²⁴(y)) + ζ(x) Δ(y) + Δ(x) ζ(y)`. -/
def IsBialgTwoCocycleCompat (ξ : H ⊗[k] H →ₗ[k] H) (ζ : H →ₗ[k] H ⊗[k] H) : Prop :=
  ∀ x y : H,
    Coalgebra.comul (ξ (x ⊗ₜ y)) + ζ (x * y) =
      (TensorProduct.map (LinearMap.mul' k H) ξ +
        TensorProduct.map ξ (LinearMap.mul' k H))
        (TensorProduct.tensorTensorTensorComm k H H H H
          (Coalgebra.comul x ⊗ₜ Coalgebra.comul y)) +
      ζ x * Coalgebra.comul y + Coalgebra.comul x * ζ y

/-- A Hopf algebra 2-cocycle is a 2-cochain `(ξ, ζ)` satisfying the algebra 2-cocycle,
coalgebra 2-cocycle, and bialgebra compatibility conditions. -/
def IsHopfTwoCocycle (c : HopfTwoCochain k H) : Prop :=
  IsAlgTwoCocycle c.xi ∧ IsCoalgTwoCocycle c.zeta ∧ IsBialgTwoCocycleCompat c.xi c.zeta

/-- A normalized Hopf algebra 2-cocycle is a Hopf algebra 2-cocycle `(ξ, ζ)` that vanishes
on units and counits: `ξ(1 ⊗ x) = 0`, `ξ(x ⊗ 1) = 0`, `(ε ⊗ 1) ∘ ζ = 0`, and
`(1 ⊗ ε) ∘ ζ = 0`. -/
def IsNormalizedHopfTwoCocycle (c : HopfTwoCochain k H) : Prop :=
  IsHopfTwoCocycle c ∧
    (∀ x : H, c.xi (1 ⊗ₜ x) = 0) ∧
    (∀ x : H, c.xi (x ⊗ₜ 1) = 0) ∧
    LinearMap.rTensor H (Coalgebra.counit (R := k)) ∘ₗ c.zeta = 0 ∧
    LinearMap.lTensor H (Coalgebra.counit (R := k)) ∘ₗ c.zeta = 0

namespace IsHopfTwoCocycle

theorem alg {c : HopfTwoCochain k H} (hc : IsHopfTwoCocycle c) : IsAlgTwoCocycle c.xi :=
  hc.1

theorem coalg {c : HopfTwoCochain k H} (hc : IsHopfTwoCocycle c) : IsCoalgTwoCocycle c.zeta :=
  hc.2.1

theorem bialg {c : HopfTwoCochain k H} (hc : IsHopfTwoCocycle c) :
    IsBialgTwoCocycleCompat c.xi c.zeta :=
  hc.2.2

end IsHopfTwoCocycle

namespace IsNormalizedHopfTwoCocycle

theorem isHopfTwoCocycle {c : HopfTwoCochain k H} (hc : IsNormalizedHopfTwoCocycle c) :
    IsHopfTwoCocycle c :=
  hc.1

theorem xi_one_tmul {c : HopfTwoCochain k H} (hc : IsNormalizedHopfTwoCocycle c) (x : H) :
    c.xi (1 ⊗ₜ x) = 0 :=
  hc.2.1 x

theorem xi_tmul_one {c : HopfTwoCochain k H} (hc : IsNormalizedHopfTwoCocycle c) (x : H) :
    c.xi (x ⊗ₜ 1) = 0 :=
  hc.2.2.1 x

theorem rTensor_counit_comp_zeta {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    LinearMap.rTensor H (Coalgebra.counit (R := k)) ∘ₗ c.zeta = 0 :=
  hc.2.2.2.1

theorem lTensor_counit_comp_zeta {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    LinearMap.lTensor H (Coalgebra.counit (R := k)) ∘ₗ c.zeta = 0 :=
  hc.2.2.2.2

end IsNormalizedHopfTwoCocycle

end Cocycles

section AntipodeDeformation

open WithConv

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The degree-1 antipode deformation map `S' : H →ₗ[k] H` associated to a Hopf 2-cochain
`(ξ, ζ)`, given by
`S'(x) = -S(x⁽¹⁾) ξ(x⁽²⁾ ⊗ S(x⁽³⁾)) - S(x⁽¹⁾) μ((1 ⊗ S) ζ(x⁽²⁾))`. -/
def antipodeDeformDeriv (c : HopfTwoCochain k H) : H →ₗ[k] H :=
  -(LinearMap.mul' k H ∘ₗ
    TensorProduct.map (HopfAlgebra.antipode k)
      (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H) ∘ₗ
    (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul) -
  LinearMap.mul' k H ∘ₗ
    TensorProduct.map (HopfAlgebra.antipode k)
      (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta) ∘ₗ
    Coalgebra.comul

@[simp]
theorem antipodeDeformDeriv_zero : antipodeDeformDeriv (0 : HopfTwoCochain k H) = 0 := by
  ext x
  simp [antipodeDeformDeriv]

private lemma toConv_antipodeDeformDeriv (c : HopfTwoCochain k H) :
    toConv (antipodeDeformDeriv c) =
      -(toConv (HopfAlgebra.antipode k) *
        (toConv (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul) +
          toConv (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta))) := by
  have hmap :
      TensorProduct.map (HopfAlgebra.antipode k)
        (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H) ∘ₗ
        (Coalgebra.comul (R := k)).lTensor H =
        TensorProduct.map (HopfAlgebra.antipode k)
          (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul) := by
    ext u v
    rfl
  apply WithConv.ofConv_injective
  simp only [antipodeDeformDeriv, mul_add, neg_add, WithConv.ofConv_neg, WithConv.ofConv_add,
    LinearMap.convMul_def]
  rw [← sub_eq_add_neg]
  congr 1
  congr 1
  have hfull := congrArg (LinearMap.mul' k H ∘ₗ · ∘ₗ Coalgebra.comul) hmap
  simpa only [LinearMap.comp_assoc] using hfull

/-- The first infinitesimal antipode deformation identity:
`ξ(1 ⊗ S)Δ + μ(1 ⊗ S)ζ + μ(1 ⊗ S')Δ = 0`. -/
theorem antipodeDeformDeriv_right_eq_zero (c : HopfTwoCochain k H) :
    c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul +
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta +
      LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).lTensor H ∘ₗ Coalgebra.comul = 0 := by
  apply WithConv.toConv_injective
  simp only [WithConv.toConv_add, WithConv.toConv_zero]
  have hmul :
      toConv (LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).lTensor H ∘ₗ Coalgebra.comul) =
        toConv (LinearMap.id : H →ₗ[k] H) * toConv (antipodeDeformDeriv c) := by
    apply WithConv.ofConv_injective
    simp only [LinearMap.convMul_def]
    ext a
    simp [LinearMap.lTensor_def]
  rw [hmul, toConv_antipodeDeformDeriv, ← mul_neg, ← mul_assoc, LinearMap.id_mul_antipode,
    one_mul, add_neg_cancel]

/-- Pointwise form of the first infinitesimal antipode deformation identity. -/
@[simp]
theorem antipodeDeformDeriv_right_apply_eq_zero (c : HopfTwoCochain k H) (x : H) :
    c.xi ((HopfAlgebra.antipode k).lTensor H (Coalgebra.comul x)) +
      LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H (c.zeta x)) +
      LinearMap.mul' k H ((antipodeDeformDeriv c).lTensor H (Coalgebra.comul x)) = 0 :=
  LinearMap.congr_fun (antipodeDeformDeriv_right_eq_zero c) x

private lemma map_algebraMap_counit_left_comp_comul (g : H →ₗ[k] H) :
    TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k) (A := H)) g ∘ₗ
        Coalgebra.comul =
      TensorProduct.mk k H H 1 ∘ₗ g := by
  have h1 :
      TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k) (A := H)) g =
        TensorProduct.map (Algebra.linearMap k H) g ∘ₗ
          (Coalgebra.counit (R := k)).rTensor H := by
    ext a b
    rfl
  rw [h1, LinearMap.comp_assoc, Coalgebra.rTensor_counit_comp_comul]
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

private lemma map_algebraMap_counit_right_comp_comul (g : H →ₗ[k] H) :
    TensorProduct.map g (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k) (A := H)) ∘ₗ
        Coalgebra.comul =
      (TensorProduct.mk k H H).flip 1 ∘ₗ g := by
  have h1 :
      TensorProduct.map g (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k) (A := H)) =
        TensorProduct.map g (Algebra.linearMap k H) ∘ₗ
          (Coalgebra.counit (R := k)).lTensor H := by
    ext a b
    rfl
  rw [h1, LinearMap.comp_assoc, Coalgebra.lTensor_counit_comp_comul]
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- Symmetry identity for `ξ` and the antipode on a normalized Hopf 2-cocycle:
`ξ(S(x⁽¹⁾) ⊗ x⁽²⁾) S(x⁽³⁾) = S(x⁽¹⁾) ξ(x⁽²⁾ ⊗ S(x⁽³⁾))`. -/
theorem antipode_xi_symm {c : HopfTwoCochain k H} (hc : IsNormalizedHopfTwoCocycle c) :
    toConv (c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul) *
        toConv (HopfAlgebra.antipode k) =
      toConv (HopfAlgebra.antipode k) *
        toConv (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul) := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  let t1 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ c.xi.rTensor H ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
  let t2 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    c.xi ∘ₗ (LinearMap.mul' k H).rTensor H ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
  let t3 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := LinearMap.mul' k H ∘ₗ c.xi.lTensor H
  let t4 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := c.xi ∘ₗ (LinearMap.mul' k H).lTensor H
  have hsum : t1 + t2 = t3 + t4 := by
    ext a b d
    exact hc.isHopfTwoCocycle.alg a b d
  let w : H →ₗ[k] H ⊗[k] (H ⊗[k] H) :=
    TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ
      (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul
  have hw_assoc :
      (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ w =
        TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H ∘ₗ Coalgebra.comul := by
    have ha :
        (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) =
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
            (TensorProduct.assoc k H H H).symm.toLinearMap := by
      ext a b d
      rfl
    dsimp [w]
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, Coalgebra.coassoc_symm]
  have ht1 :
      t1 ∘ₗ w = (toConv (c.xi ∘ₗ S.rTensor H ∘ₗ Coalgebra.comul) * toConv S).ofConv := by
    have hmap :
        LinearMap.mul' k H ∘ₗ c.xi.rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H =
          LinearMap.mul' k H ∘ₗ
            TensorProduct.map (c.xi ∘ₗ S.rTensor H ∘ₗ Coalgebra.comul) S := by
      ext u v
      rfl
    dsimp [t1]
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hw_assoc]
    simp only [LinearMap.convMul_def]
    have hfull := congrArg (· ∘ₗ Coalgebra.comul) hmap
    simpa only [LinearMap.comp_assoc] using hfull
  have ht2 : t2 ∘ₗ w = 0 := by
    have h1 :
        (LinearMap.mul' k H).rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H =
          TensorProduct.map (LinearMap.mul' k H ∘ₗ S.rTensor H ∘ₗ Coalgebra.comul) S := by
      ext u v
      rfl
    have hcomp :
        (LinearMap.mul' k H).rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H ∘ₗ Coalgebra.comul =
          TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit) S ∘ₗ
            Coalgebra.comul := by
      rw [← LinearMap.comp_assoc (f := Coalgebra.comul),
        ← LinearMap.comp_assoc (h := (LinearMap.mul' k H).rTensor H), h1,
        HopfAlgebra.mul_antipode_rTensor_comul]
    dsimp [t2]
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hw_assoc, hcomp,
      map_algebraMap_counit_left_comp_comul]
    ext x
    exact hc.xi_one_tmul (S x)
  have ht3 :
      t3 ∘ₗ w = (toConv S * toConv (c.xi ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul)).ofConv := by
    have hmap :
        LinearMap.mul' k H ∘ₗ c.xi.lTensor H ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H =
          LinearMap.mul' k H ∘ₗ
            TensorProduct.map S (c.xi ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul) := by
      ext u v
      rfl
    dsimp [t3, w]
    simp only [LinearMap.convMul_def]
    have hfull := congrArg (· ∘ₗ Coalgebra.comul) hmap
    simpa only [LinearMap.comp_assoc] using hfull
  have ht4 : t4 ∘ₗ w = 0 := by
    have h1 :
        (LinearMap.mul' k H).lTensor H ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H =
          TensorProduct.map S (LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul) := by
      ext u v
      rfl
    have hcomp :
        (LinearMap.mul' k H).lTensor H ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul =
          TensorProduct.map S (Algebra.linearMap k H ∘ₗ Coalgebra.counit) ∘ₗ
            Coalgebra.comul := by
      rw [← LinearMap.comp_assoc (f := Coalgebra.comul),
        ← LinearMap.comp_assoc (h := (LinearMap.mul' k H).lTensor H), h1,
        HopfAlgebra.mul_antipode_lTensor_comul]
    dsimp [t4, w]
    simp only [LinearMap.comp_assoc]
    rw [hcomp, map_algebraMap_counit_right_comp_comul]
    ext x
    exact hc.xi_tmul_one (S x)
  have hcomp_eq : (t1 + t2) ∘ₗ w = (t3 + t4) ∘ₗ w := congrArg (· ∘ₗ w) hsum
  simp only [LinearMap.add_comp, ht1, ht2, ht3, ht4, add_zero] at hcomp_eq
  exact WithConv.ofConv_injective hcomp_eq

/-- Symmetry identity for `ζ` and the antipode on a normalized Hopf 2-cocycle:
`S(x⁽¹⁾) μ((1 ⊗ S) ζ(x⁽²⁾)) = μ((S ⊗ 1) ζ(x⁽¹⁾)) S(x⁽²⁾)`. -/
theorem antipode_zeta_symm {c : HopfTwoCochain k H} (hc : IsNormalizedHopfTwoCocycle c) :
    toConv (HopfAlgebra.antipode k) *
        toConv (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta) =
      toConv (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta) *
        toConv (HopfAlgebra.antipode k) := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  let mR : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H).rTensor H ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
      TensorProduct.map S (TensorProduct.map LinearMap.id S)
  let mL : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H).lTensor H ∘ₗ
      TensorProduct.map S (TensorProduct.map LinearMap.id S)
  have hmEq : mR = mL := by
    ext a b d
    simp [mR, mL, mul_assoc]
  have hcoalg := congrArg (mR ∘ₗ ·) hc.isHopfTwoCocycle.coalg
  simp only [LinearMap.comp_add] at hcoalg
  have hl1 :
      mR ∘ₗ (c.zeta.lTensor H ∘ₗ Coalgebra.comul) =
        (toConv S * toConv (LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ c.zeta)).ofConv := by
    have hmap :
        LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H).lTensor H ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ c.zeta.lTensor H =
          LinearMap.mul' k H ∘ₗ
            TensorProduct.map S (LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ c.zeta) := by
      ext u v
      rfl
    rw [hmEq]
    dsimp [mL]
    simp only [LinearMap.convMul_def]
    have hfull := congrArg (· ∘ₗ Coalgebra.comul) hmap
    simpa only [LinearMap.comp_assoc] using hfull
  have hl2 : mR ∘ₗ ((Coalgebra.comul (R := k)).lTensor H ∘ₗ c.zeta) = 0 := by
    have h1 :
        (LinearMap.mul' k H).lTensor H ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H =
          TensorProduct.map S (LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul) := by
      ext u v
      rfl
    have h2 :
        TensorProduct.map S
            (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k) (A := H)) =
          TensorProduct.map S (Algebra.linearMap k H) ∘ₗ
            (Coalgebra.counit (R := k)).lTensor H := by
      ext u v
      rfl
    have hcomp :
        (LinearMap.mul' k H).lTensor H ∘ₗ
          TensorProduct.map S (TensorProduct.map LinearMap.id S) ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H ∘ₗ c.zeta = 0 := by
      rw [← LinearMap.comp_assoc (f := c.zeta),
        ← LinearMap.comp_assoc (h := (LinearMap.mul' k H).lTensor H), h1,
        HopfAlgebra.mul_antipode_lTensor_comul, h2, LinearMap.comp_assoc,
        hc.lTensor_counit_comp_zeta, LinearMap.comp_zero]
    rw [hmEq]
    dsimp [mL]
    simp only [LinearMap.comp_assoc]
    rw [hcomp, LinearMap.comp_zero]
  have hr_assoc :
      mR ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
        LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H).rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S := by
    ext a b d
    rfl
  have hr1 :
      mR ∘ₗ (TensorProduct.assoc k H H H ∘ₗ (c.zeta.rTensor H ∘ₗ Coalgebra.comul)) =
        (toConv (LinearMap.mul' k H ∘ₗ S.rTensor H ∘ₗ c.zeta) * toConv S).ofConv := by
    have hmap :
        LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H).rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ c.zeta.rTensor H =
          LinearMap.mul' k H ∘ₗ
            TensorProduct.map (LinearMap.mul' k H ∘ₗ S.rTensor H ∘ₗ c.zeta) S := by
      ext u v
      rfl
    rw [← LinearMap.comp_assoc (h := mR), hr_assoc]
    simp only [LinearMap.convMul_def]
    have hfull := congrArg (· ∘ₗ Coalgebra.comul) hmap
    simpa only [LinearMap.comp_assoc] using hfull
  have hr2 :
      mR ∘ₗ (TensorProduct.assoc k H H H ∘ₗ
          ((Coalgebra.comul (R := k)).rTensor H ∘ₗ c.zeta)) = 0 := by
    have h1 :
        (LinearMap.mul' k H).rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H =
          TensorProduct.map (LinearMap.mul' k H ∘ₗ S.rTensor H ∘ₗ Coalgebra.comul) S := by
      ext u v
      rfl
    have h2 :
        TensorProduct.map
            (Algebra.linearMap k H ∘ₗ Coalgebra.counit (R := k) (A := H)) S =
          TensorProduct.map (Algebra.linearMap k H) S ∘ₗ
            (Coalgebra.counit (R := k)).rTensor H := by
      ext u v
      rfl
    have hcomp :
        (LinearMap.mul' k H).rTensor H ∘ₗ
          TensorProduct.map (TensorProduct.map S LinearMap.id) S ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H ∘ₗ c.zeta = 0 := by
      rw [← LinearMap.comp_assoc (f := c.zeta),
        ← LinearMap.comp_assoc (h := (LinearMap.mul' k H).rTensor H), h1,
        HopfAlgebra.mul_antipode_rTensor_comul, h2, LinearMap.comp_assoc,
        hc.rTensor_counit_comp_zeta, LinearMap.comp_zero]
    rw [← LinearMap.comp_assoc (h := mR), hr_assoc]
    simp only [LinearMap.comp_assoc]
    rw [hcomp, LinearMap.comp_zero]
  rw [hl1, hl2, add_zero, hr1, hr2, add_zero] at hcoalg
  exact WithConv.ofConv_injective hcoalg

private lemma toConv_antipodeDeformDeriv_eq_left {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    toConv (antipodeDeformDeriv c) =
      -((toConv (c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul) +
          toConv (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta)) *
        toConv (HopfAlgebra.antipode k)) := by
  rw [toConv_antipodeDeformDeriv, mul_add, ← antipode_xi_symm hc, antipode_zeta_symm hc, add_mul]

/-- Alternative symmetric expression for `antipodeDeformDeriv` on a normalized Hopf 2-cocycle:
`S'(x) = -ξ(S(x⁽¹⁾) ⊗ x⁽²⁾) S(x⁽³⁾) - μ((S ⊗ 1) ζ(x⁽¹⁾)) S(x⁽²⁾)`. -/
theorem antipodeDeformDeriv_eq_left {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    antipodeDeformDeriv c =
      -(LinearMap.mul' k H ∘ₗ
        TensorProduct.map (c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul)
          (HopfAlgebra.antipode k) ∘ₗ Coalgebra.comul) -
      LinearMap.mul' k H ∘ₗ
        TensorProduct.map
          (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta)
          (HopfAlgebra.antipode k) ∘ₗ Coalgebra.comul := by
  have h := congrArg WithConv.ofConv (toConv_antipodeDeformDeriv_eq_left hc)
  simp only [add_mul, neg_add, WithConv.ofConv_neg, WithConv.ofConv_add,
    LinearMap.convMul_def] at h
  rw [h, ← sub_eq_add_neg]

/-- The second infinitesimal antipode deformation identity for a normalized Hopf 2-cocycle:
`ξ(S ⊗ 1)Δ + μ(S ⊗ 1)ζ + μ(S' ⊗ 1)Δ = 0`. -/
theorem antipodeDeformDeriv_left_eq_zero {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul +
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta +
      LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).rTensor H ∘ₗ Coalgebra.comul = 0 := by
  apply WithConv.toConv_injective
  simp only [WithConv.toConv_add, WithConv.toConv_zero]
  have hmul :
      toConv (LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).rTensor H ∘ₗ Coalgebra.comul) =
        toConv (antipodeDeformDeriv c) * toConv (LinearMap.id : H →ₗ[k] H) := by
    apply WithConv.ofConv_injective
    simp only [LinearMap.convMul_def, WithConv.ofConv_toConv]
    ext a
    simp [LinearMap.rTensor_def]
  rw [hmul, toConv_antipodeDeformDeriv_eq_left hc, ← neg_mul, mul_assoc,
    LinearMap.antipode_mul_id, mul_one, add_neg_cancel]

/-- Pointwise form of the second infinitesimal antipode deformation identity. -/
theorem antipodeDeformDeriv_left_apply_eq_zero {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) (x : H) :
    c.xi ((HopfAlgebra.antipode k).rTensor H (Coalgebra.comul x)) +
      LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (c.zeta x)) +
      LinearMap.mul' k H ((antipodeDeformDeriv c).rTensor H (Coalgebra.comul x)) = 0 :=
  LinearMap.congr_fun (antipodeDeformDeriv_left_eq_zero hc) x

/-- Combined infinitesimal antipode deformation identities for a normalized Hopf 2-cocycle. -/
theorem IsNormalizedHopfTwoCocycle.antipode_deform_eq {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) :
    (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul +
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta +
      LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).lTensor H ∘ₗ Coalgebra.comul = 0) ∧
    (c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul +
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta +
      LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).rTensor H ∘ₗ Coalgebra.comul = 0) :=
  ⟨antipodeDeformDeriv_right_eq_zero c, antipodeDeformDeriv_left_eq_zero hc⟩

/-- Uniqueness of the degree-1 antipode deformation map from the right antipode equation. -/
theorem eq_antipodeDeformDeriv_of_right {c : HopfTwoCochain k H} {T : H →ₗ[k] H}
    (hT : c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul +
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta +
      LinearMap.mul' k H ∘ₗ T.lTensor H ∘ₗ Coalgebra.comul = 0) :
    T = antipodeDeformDeriv c := by
  have hdiff :
      LinearMap.mul' k H ∘ₗ (T - antipodeDeformDeriv c).lTensor H ∘ₗ Coalgebra.comul = 0 := by
    have hsub :
        (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul +
          LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta +
          LinearMap.mul' k H ∘ₗ T.lTensor H ∘ₗ Coalgebra.comul) -
        (c.xi ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ Coalgebra.comul +
          LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H ∘ₗ c.zeta +
          LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).lTensor H ∘ₗ Coalgebra.comul) = 0 := by
      rw [hT, antipodeDeformDeriv_right_eq_zero c, sub_zero]
    simp only [LinearMap.lTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    rw [← hsub]
    abel
  have hconv :
      toConv (LinearMap.id : H →ₗ[k] H) * toConv (T - antipodeDeformDeriv c) = 0 := by
    apply WithConv.ofConv_injective
    simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, WithConv.ofConv_zero]
    convert hdiff using 2
    ext a
    simp [LinearMap.lTensor_def]
  have hzero : toConv (T - antipodeDeformDeriv c) = 0 := by
    calc toConv (T - antipodeDeformDeriv c)
        = (toConv (HopfAlgebra.antipode k) * toConv (LinearMap.id : H →ₗ[k] H)) *
            toConv (T - antipodeDeformDeriv c) := by
          rw [LinearMap.antipode_mul_id, one_mul]
      _ = toConv (HopfAlgebra.antipode k) *
            (toConv (LinearMap.id : H →ₗ[k] H) * toConv (T - antipodeDeformDeriv c)) :=
          mul_assoc _ _ _
      _ = 0 := by rw [hconv, mul_zero]
  exact sub_eq_zero.mp (WithConv.toConv_injective hzero)

/-- Uniqueness of the degree-1 antipode deformation map from the left antipode equation. -/
theorem eq_antipodeDeformDeriv_of_left {c : HopfTwoCochain k H}
    (hc : IsNormalizedHopfTwoCocycle c) {T : H →ₗ[k] H}
    (hT : c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul +
      LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta +
      LinearMap.mul' k H ∘ₗ T.rTensor H ∘ₗ Coalgebra.comul = 0) :
    T = antipodeDeformDeriv c := by
  have hdiff :
      LinearMap.mul' k H ∘ₗ (T - antipodeDeformDeriv c).rTensor H ∘ₗ Coalgebra.comul = 0 := by
    have hsub :
        (c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul +
          LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta +
          LinearMap.mul' k H ∘ₗ T.rTensor H ∘ₗ Coalgebra.comul) -
        (c.xi ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ Coalgebra.comul +
          LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H ∘ₗ c.zeta +
          LinearMap.mul' k H ∘ₗ (antipodeDeformDeriv c).rTensor H ∘ₗ Coalgebra.comul) = 0 := by
      rw [hT, antipodeDeformDeriv_left_eq_zero hc, sub_zero]
    simp only [LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    rw [← hsub]
    abel
  have hconv :
      toConv (T - antipodeDeformDeriv c) * toConv (LinearMap.id : H →ₗ[k] H) = 0 := by
    apply WithConv.ofConv_injective
    simp only [LinearMap.convMul_def, WithConv.ofConv_toConv, WithConv.ofConv_zero]
    convert hdiff using 2
    ext a
    simp [LinearMap.rTensor_def]
  have hzero : toConv (T - antipodeDeformDeriv c) = 0 := by
    calc toConv (T - antipodeDeformDeriv c)
        = toConv (T - antipodeDeformDeriv c) *
            (toConv (LinearMap.id : H →ₗ[k] H) * toConv (HopfAlgebra.antipode k)) := by
          rw [LinearMap.id_mul_antipode, mul_one]
      _ = (toConv (T - antipodeDeformDeriv c) * toConv (LinearMap.id : H →ₗ[k] H)) *
            toConv (HopfAlgebra.antipode k) :=
          (mul_assoc _ _ _).symm
      _ = 0 := by rw [hconv, zero_mul]
  exact sub_eq_zero.mp (WithConv.toConv_injective hzero)

end AntipodeDeformation

section CoboundariesAndCohomology

/-- The 1-coboundary map `δ¹ : Hom(H, H) → C²(H, H)` sending a linear map `f : H →ₗ[k] H` to
`(f ∘ μ - μ ∘ (f ⊗ 1) - μ ∘ (1 ⊗ f), (f ⊗ 1) ∘ Δ + (1 ⊗ f) ∘ Δ - Δ ∘ f)`. -/
def hopfCoboundary1 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    (H →ₗ[k] H) →ₗ[k] HopfTwoCochain k H where
  toFun f :=
    { xi := f ∘ₗ LinearMap.mul' k H - LinearMap.mul' k H ∘ₗ f.rTensor H -
        LinearMap.mul' k H ∘ₗ f.lTensor H
      zeta := f.rTensor H ∘ₗ Coalgebra.comul + f.lTensor H ∘ₗ Coalgebra.comul -
        Coalgebra.comul ∘ₗ f }
  map_add' f g := by
    ext x y
    · simp
      abel
    · simp
      abel
  map_smul' r f := by
    ext x y
    · simp
      module
    · simp
      module

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

@[simp]
theorem hopfCoboundary1_xi (f : H →ₗ[k] H) :
    (hopfCoboundary1 k H f).xi =
      f ∘ₗ LinearMap.mul' k H - LinearMap.mul' k H ∘ₗ f.rTensor H -
        LinearMap.mul' k H ∘ₗ f.lTensor H :=
  rfl

@[simp]
theorem hopfCoboundary1_zeta (f : H →ₗ[k] H) :
    (hopfCoboundary1 k H f).zeta =
      f.rTensor H ∘ₗ Coalgebra.comul + f.lTensor H ∘ₗ Coalgebra.comul -
        Coalgebra.comul ∘ₗ f :=
  rfl

@[simp]
theorem hopfCoboundary1_xi_tmul (f : H →ₗ[k] H) (x y : H) :
    (hopfCoboundary1 k H f).xi (x ⊗ₜ y) = f (x * y) - f x * y - x * f y := by
  simp

private lemma isAlgTwoCocycle_coboundary (f : H →ₗ[k] H) :
    IsAlgTwoCocycle (hopfCoboundary1 k H f).xi := by
  intro x y z
  simp only [hopfCoboundary1_xi_tmul, sub_mul, mul_sub, mul_assoc]
  abel

private lemma isCoalgTwoCocycle_coboundary (f : H →ₗ[k] H) :
    IsCoalgTwoCocycle (hopfCoboundary1 k H f).zeta := by
  have h1 :
      (Coalgebra.comul (R := k) ∘ₗ f).lTensor H =
        (Coalgebra.comul (R := k)).lTensor H ∘ₗ f.lTensor H := by
    ext a b
    rfl
  have h2 :
      (Coalgebra.comul (R := k) ∘ₗ f).rTensor H =
        (Coalgebra.comul (R := k)).rTensor H ∘ₗ f.rTensor H := by
    ext a b
    rfl
  have hco_fx :
      (Coalgebra.comul (R := k)).lTensor H ∘ₗ Coalgebra.comul ∘ₗ f =
        (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H ∘ₗ Coalgebra.comul ∘ₗ f := by
    rw [← LinearMap.comp_assoc (h := (Coalgebra.comul (R := k)).lTensor H), ← Coalgebra.coassoc]
    simp only [LinearMap.comp_assoc]
  have h_r_l :
      (f.rTensor H ∘ₗ Coalgebra.comul).lTensor H ∘ₗ Coalgebra.comul =
        (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
          (f.lTensor H ∘ₗ Coalgebra.comul).rTensor H ∘ₗ Coalgebra.comul := by
    have hnat :
        (f.rTensor H ∘ₗ Coalgebra.comul).lTensor H =
          (f.rTensor H).lTensor H ∘ₗ (Coalgebra.comul (R := k)).lTensor H := by
      ext a b
      rfl
    have hcomm :
        (f.rTensor H).lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
          (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (f.lTensor H).rTensor H := by
      ext a b d
      rfl
    have hcomp :
        (f.lTensor H).rTensor H ∘ₗ (Coalgebra.comul (R := k)).rTensor H =
          (f.lTensor H ∘ₗ Coalgebra.comul).rTensor H := by
      ext a b
      rfl
    have hmid :
        ((f.rTensor H).lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap) ∘ₗ
          ((Coalgebra.comul (R := k)).rTensor H ∘ₗ Coalgebra.comul) =
          (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
            (f.lTensor H ∘ₗ Coalgebra.comul).rTensor H ∘ₗ Coalgebra.comul := by
      rw [hcomm, LinearMap.comp_assoc, ← LinearMap.comp_assoc (h := (f.lTensor H).rTensor H),
        hcomp]
    rw [hnat, LinearMap.comp_assoc, ← Coalgebra.coassoc,
      ← LinearMap.comp_assoc (h := (f.rTensor H).lTensor H), hmid]
  have h_l_l :
      (f.lTensor H ∘ₗ Coalgebra.comul).lTensor H ∘ₗ Coalgebra.comul =
        (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
          (Coalgebra.comul (R := k)).rTensor H ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul := by
    have hnat :
        (f.lTensor H ∘ₗ Coalgebra.comul).lTensor H =
          (f.lTensor H).lTensor H ∘ₗ (Coalgebra.comul (R := k)).lTensor H := by
      ext a b
      rfl
    have hcomm :
        (f.lTensor H).lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
          (TensorProduct.assoc k H H H).toLinearMap ∘ₗ f.lTensor (H ⊗[k] H) := by
      ext a b d
      rfl
    have hcomp :
        f.lTensor (H ⊗[k] H) ∘ₗ (Coalgebra.comul (R := k)).rTensor H =
          (Coalgebra.comul (R := k)).rTensor H ∘ₗ f.lTensor H := by
      ext a b
      rfl
    have hmid :
        ((f.lTensor H).lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap) ∘ₗ
          ((Coalgebra.comul (R := k)).rTensor H ∘ₗ Coalgebra.comul) =
          (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
            (Coalgebra.comul (R := k)).rTensor H ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul := by
      rw [hcomm, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc (h := f.lTensor (H ⊗[k] H)), hcomp,
        ← LinearMap.comp_assoc (h := (Coalgebra.comul (R := k)).rTensor H)]
    rw [hnat, LinearMap.comp_assoc, ← Coalgebra.coassoc,
      ← LinearMap.comp_assoc (h := (f.lTensor H).lTensor H), hmid]
  have h_l_r :
      (Coalgebra.comul (R := k)).lTensor H ∘ₗ f.rTensor H ∘ₗ Coalgebra.comul =
        (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
          (f.rTensor H ∘ₗ Coalgebra.comul).rTensor H ∘ₗ Coalgebra.comul := by
    have hcomm1 :
        (Coalgebra.comul (R := k)).lTensor H ∘ₗ f.rTensor H =
          f.rTensor (H ⊗[k] H) ∘ₗ (Coalgebra.comul (R := k)).lTensor H := by
      ext a b
      rfl
    have hcomm2 :
        f.rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
          (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (f.rTensor H).rTensor H := by
      ext a b d
      rfl
    have hcomp :
        (f.rTensor H).rTensor H ∘ₗ (Coalgebra.comul (R := k)).rTensor H =
          (f.rTensor H ∘ₗ Coalgebra.comul).rTensor H := by
      ext a b
      rfl
    have hmid :
        (f.rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k H H H).toLinearMap) ∘ₗ
          ((Coalgebra.comul (R := k)).rTensor H ∘ₗ Coalgebra.comul) =
          (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
            (f.rTensor H ∘ₗ Coalgebra.comul).rTensor H ∘ₗ Coalgebra.comul := by
      rw [hcomm2, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc (h := (f.rTensor H).rTensor H), hcomp]
    rw [← LinearMap.comp_assoc (h := (Coalgebra.comul (R := k)).lTensor H), hcomm1,
      LinearMap.comp_assoc, ← Coalgebra.coassoc,
      ← LinearMap.comp_assoc (h := f.rTensor (H ⊗[k] H)), hmid]
  unfold IsCoalgTwoCocycle
  rw [hopfCoboundary1_zeta]
  simp only [LinearMap.lTensor_add, LinearMap.lTensor_sub, LinearMap.rTensor_add,
    LinearMap.rTensor_sub, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub]
  rw [h1, h2]
  simp only [LinearMap.comp_assoc]
  rw [hco_fx, h_r_l, h_l_l, h_l_r]
  abel

private lemma bialgCompat_coboundary_aux (f : H →ₗ[k] H) (u v : H ⊗[k] H) :
    (f.rTensor H + f.lTensor H) (u * v) =
      (TensorProduct.map (LinearMap.mul' k H) (hopfCoboundary1 k H f).xi +
        TensorProduct.map (hopfCoboundary1 k H f).xi (LinearMap.mul' k H))
        (TensorProduct.tensorTensorTensorComm k H H H H (u ⊗ₜ v)) +
      (f.rTensor H u + f.lTensor H u) * v + u * (f.rTensor H v + f.lTensor H v) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [add_mul, mul_add, map_add, TensorProduct.add_tmul, hu₁, hu₂]
    abel
  | tmul x₁ x₂ =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [mul_add, add_mul, map_add, TensorProduct.tmul_add, hv₁, hv₂]
      abel
    | tmul y₁ y₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.add_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hopfCoboundary1_xi_tmul, TensorProduct.tmul_sub,
        TensorProduct.sub_tmul, add_mul, mul_add]
      abel

private lemma isBialgTwoCocycleCompat_coboundary (f : H →ₗ[k] H) :
    IsBialgTwoCocycleCompat (hopfCoboundary1 k H f).xi (hopfCoboundary1 k H f).zeta := by
  intro x y
  have haux := bialgCompat_coboundary_aux f (Coalgebra.comul x) (Coalgebra.comul y)
  simp only [hopfCoboundary1_xi_tmul, hopfCoboundary1_zeta, map_sub, Bialgebra.comul_mul,
    LinearMap.sub_apply, LinearMap.comp_apply, ← LinearMap.add_comp, sub_mul, mul_sub]
  rw [haux]
  simp only [LinearMap.add_apply]
  abel

/-- Every 1-coboundary `hopfCoboundary1 k H f` is a Hopf algebra 2-cocycle. -/
theorem isHopfTwoCocycle_hopfCoboundary1 (f : H →ₗ[k] H) :
    IsHopfTwoCocycle (hopfCoboundary1 k H f) :=
  ⟨isAlgTwoCocycle_coboundary f, isCoalgTwoCocycle_coboundary f,
    isBialgTwoCocycleCompat_coboundary f⟩

private lemma isAlgTwoCocycle_zero : IsAlgTwoCocycle (0 : H ⊗[k] H →ₗ[k] H) := by
  intro x y z
  simp

private lemma isAlgTwoCocycle_add {ξ₁ ξ₂ : H ⊗[k] H →ₗ[k] H}
    (h₁ : IsAlgTwoCocycle ξ₁) (h₂ : IsAlgTwoCocycle ξ₂) : IsAlgTwoCocycle (ξ₁ + ξ₂) := by
  intro x y z
  simp only [LinearMap.add_apply, add_mul, mul_add]
  rw [add_add_add_comm, h₁ x y z, h₂ x y z, add_add_add_comm]

private lemma isAlgTwoCocycle_smul (r : k) {ξ : H ⊗[k] H →ₗ[k] H} (h : IsAlgTwoCocycle ξ) :
    IsAlgTwoCocycle (r • ξ) := by
  intro x y z
  simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_add, h x y z]

private lemma isCoalgTwoCocycle_zero : IsCoalgTwoCocycle (0 : H →ₗ[k] H ⊗[k] H) := by
  simp [IsCoalgTwoCocycle]

private lemma isCoalgTwoCocycle_add {ζ₁ ζ₂ : H →ₗ[k] H ⊗[k] H}
    (h₁ : IsCoalgTwoCocycle ζ₁) (h₂ : IsCoalgTwoCocycle ζ₂) : IsCoalgTwoCocycle (ζ₁ + ζ₂) := by
  rw [isCoalgTwoCocycle_iff] at h₁ h₂ ⊢
  intro x
  simp only [LinearMap.lTensor_add, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  rw [add_add_add_comm, h₁ x, h₂ x]
  simp only [map_add]
  abel

private lemma isCoalgTwoCocycle_smul (r : k) {ζ : H →ₗ[k] H ⊗[k] H}
    (h : IsCoalgTwoCocycle ζ) : IsCoalgTwoCocycle (r • ζ) := by
  rw [isCoalgTwoCocycle_iff] at h ⊢
  intro x
  simp only [LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
    ← smul_add, h x]

private lemma isBialgTwoCocycleCompat_zero :
    IsBialgTwoCocycleCompat (0 : H ⊗[k] H →ₗ[k] H) (0 : H →ₗ[k] H ⊗[k] H) := by
  intro x y
  simp

private lemma isBialgTwoCocycleCompat_add {ξ₁ ξ₂ : H ⊗[k] H →ₗ[k] H}
    {ζ₁ ζ₂ : H →ₗ[k] H ⊗[k] H}
    (h₁ : IsBialgTwoCocycleCompat ξ₁ ζ₁) (h₂ : IsBialgTwoCocycleCompat ξ₂ ζ₂) :
    IsBialgTwoCocycleCompat (ξ₁ + ξ₂) (ζ₁ + ζ₂) := by
  intro x y
  have hmap :
      TensorProduct.map (LinearMap.mul' k H) (ξ₁ + ξ₂) +
        TensorProduct.map (ξ₁ + ξ₂) (LinearMap.mul' k H) =
      (TensorProduct.map (LinearMap.mul' k H) ξ₁ +
        TensorProduct.map ξ₁ (LinearMap.mul' k H)) +
      (TensorProduct.map (LinearMap.mul' k H) ξ₂ +
        TensorProduct.map ξ₂ (LinearMap.mul' k H)) := by
    rw [TensorProduct.map_add_right, TensorProduct.map_add_left]
    abel
  rw [hmap]
  simp only [LinearMap.add_apply, map_add, add_mul, mul_add]
  calc
    (Coalgebra.comul (ξ₁ (x ⊗ₜ y)) + Coalgebra.comul (ξ₂ (x ⊗ₜ y))) +
        (ζ₁ (x * y) + ζ₂ (x * y))
      = (Coalgebra.comul (ξ₁ (x ⊗ₜ y)) + ζ₁ (x * y)) +
          (Coalgebra.comul (ξ₂ (x ⊗ₜ y)) + ζ₂ (x * y)) := by abel
    _ = _ := by
      rw [h₁ x y, h₂ x y]
      simp only [LinearMap.add_apply]
      abel

private lemma isBialgTwoCocycleCompat_smul (r : k) {ξ : H ⊗[k] H →ₗ[k] H}
    {ζ : H →ₗ[k] H ⊗[k] H} (h : IsBialgTwoCocycleCompat ξ ζ) :
    IsBialgTwoCocycleCompat (r • ξ) (r • ζ) := by
  intro x y
  have hmap :
      TensorProduct.map (LinearMap.mul' k H) (r • ξ) +
        TensorProduct.map (r • ξ) (LinearMap.mul' k H) =
      r • (TensorProduct.map (LinearMap.mul' k H) ξ +
        TensorProduct.map ξ (LinearMap.mul' k H)) := by
    rw [TensorProduct.map_smul_right, TensorProduct.map_smul_left, smul_add]
  simp only [LinearMap.smul_apply, map_smul, smul_mul_assoc, mul_smul_comm]
  rw [hmap, LinearMap.smul_apply, ← smul_add, ← smul_add, ← smul_add, h x y]

/-- The zero 2-cochain is a Hopf algebra 2-cocycle. -/
theorem isHopfTwoCocycle_zero : IsHopfTwoCocycle (0 : HopfTwoCochain k H) :=
  ⟨isAlgTwoCocycle_zero, isCoalgTwoCocycle_zero, isBialgTwoCocycleCompat_zero⟩

/-- The sum of two Hopf algebra 2-cocycles is a Hopf algebra 2-cocycle. -/
theorem isHopfTwoCocycle_add {c d : HopfTwoCochain k H}
    (hc : IsHopfTwoCocycle c) (hd : IsHopfTwoCocycle d) : IsHopfTwoCocycle (c + d) :=
  ⟨isAlgTwoCocycle_add hc.1 hd.1, isCoalgTwoCocycle_add hc.2.1 hd.2.1,
    isBialgTwoCocycleCompat_add hc.2.2 hd.2.2⟩

/-- A scalar multiple of a Hopf algebra 2-cocycle is a Hopf algebra 2-cocycle. -/
theorem isHopfTwoCocycle_smul (r : k) {c : HopfTwoCochain k H} (hc : IsHopfTwoCocycle c) :
    IsHopfTwoCocycle (r • c) :=
  ⟨isAlgTwoCocycle_smul r hc.1, isCoalgTwoCocycle_smul r hc.2.1,
    isBialgTwoCocycleCompat_smul r hc.2.2⟩

/-- For a normalized 1-coboundary `δ¹(f)`, the unique degree-1 antipode deformation map
`S' = antipodeDeformDeriv (δ¹ f)` equals `f ∘ S - S ∘ f`. -/
theorem antipodeDeformDeriv_hopfCoboundary1 (f : H →ₗ[k] H)
    (hc : IsNormalizedHopfTwoCocycle (hopfCoboundary1 k H f)) :
    antipodeDeformDeriv (hopfCoboundary1 k H f) =
      f ∘ₗ HopfAlgebra.antipode k - HopfAlgebra.antipode k ∘ₗ f := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  have hf1 : f 1 = 0 := by
    have hxi := hc.xi_one_tmul 1
    simp only [hopfCoboundary1_xi_tmul, mul_one, one_mul, sub_self, zero_sub, neg_eq_zero] at hxi
    exact hxi
  have hf_alg : f ∘ₗ Algebra.linearMap k H = 0 := by
    ext
    simp [hf1]
  have hcf : Coalgebra.counit (R := k) ∘ₗ f = 0 := by
    let Φ : H ⊗[k] H →ₗ[k] k :=
      (TensorProduct.lid k k).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).rTensor k ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor H
    have hΦ_r : Φ ∘ₗ f.rTensor H ∘ₗ Coalgebra.comul = Coalgebra.counit (R := k) ∘ₗ f := by
      have h1 :
          Φ ∘ₗ f.rTensor H =
            (Coalgebra.counit (R := k) ∘ₗ f) ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k)).lTensor H := by
        ext a b
        simp [Φ, mul_comm]
      have h2 :
          (TensorProduct.rid k H).toLinearMap ∘ₗ (TensorProduct.mk k H k).flip 1 =
            (LinearMap.id : H →ₗ[k] H) := by
        ext x
        simp
      dsimp only [Φ]
      calc ((TensorProduct.lid k k).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).rTensor k ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).lTensor H) ∘ₗ
            f.rTensor H ∘ₗ Coalgebra.comul
          = (Φ ∘ₗ f.rTensor H) ∘ₗ Coalgebra.comul := by
              simp only [Φ, LinearMap.comp_assoc]
        _ = (Coalgebra.counit (R := k) ∘ₗ f) ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ
              ((Coalgebra.counit (R := k)).lTensor H ∘ₗ Coalgebra.comul) := by
            rw [h1]
            simp only [LinearMap.comp_assoc]
        _ = (Coalgebra.counit (R := k) ∘ₗ f) ∘ₗ
              ((TensorProduct.rid k H).toLinearMap ∘ₗ (TensorProduct.mk k H k).flip 1) := by
            rw [Coalgebra.lTensor_counit_comp_comul, LinearMap.comp_assoc]
        _ = Coalgebra.counit (R := k) ∘ₗ f := by
            rw [h2, LinearMap.comp_id]
    have hΦ_l : Φ ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul = Coalgebra.counit (R := k) ∘ₗ f := by
      have h1 :
          Φ ∘ₗ f.lTensor H =
            (Coalgebra.counit (R := k) ∘ₗ f) ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k)).rTensor H := by
        ext a b
        simp [Φ]
      have h2 :
          (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.mk k k H 1 =
            (LinearMap.id : H →ₗ[k] H) := by
        ext x
        simp
      dsimp only [Φ]
      calc ((TensorProduct.lid k k).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).rTensor k ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).lTensor H) ∘ₗ
            f.lTensor H ∘ₗ Coalgebra.comul
          = (Φ ∘ₗ f.lTensor H) ∘ₗ Coalgebra.comul := by
              simp only [Φ, LinearMap.comp_assoc]
        _ = (Coalgebra.counit (R := k) ∘ₗ f) ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ
              ((Coalgebra.counit (R := k)).rTensor H ∘ₗ Coalgebra.comul) := by
            rw [h1]
            simp only [LinearMap.comp_assoc]
        _ = (Coalgebra.counit (R := k) ∘ₗ f) ∘ₗ
              ((TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.mk k k H 1) := by
            rw [Coalgebra.rTensor_counit_comp_comul, LinearMap.comp_assoc]
        _ = Coalgebra.counit (R := k) ∘ₗ f := by
            rw [h2, LinearMap.comp_id]
    have hΦ_c : Φ ∘ₗ Coalgebra.comul = Coalgebra.counit (R := k) := by
      have h1 :
          (TensorProduct.lid k k).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := H)).rTensor k ∘ₗ
            (TensorProduct.mk k H k).flip 1 =
            Coalgebra.counit (R := k) := by
        ext x
        simp
      dsimp only [Φ]
      calc ((TensorProduct.lid k k).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).rTensor k ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).lTensor H) ∘ₗ Coalgebra.comul
          = (TensorProduct.lid k k).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).rTensor k ∘ₗ
              ((Coalgebra.counit (R := k) (A := H)).lTensor H ∘ₗ Coalgebra.comul) := by
            simp only [LinearMap.comp_assoc]
        _ = Coalgebra.counit (R := k) := by
            rw [Coalgebra.lTensor_counit_comp_comul, h1]
    have hzero : Φ ∘ₗ (hopfCoboundary1 k H f).zeta = 0 := by
      calc Φ ∘ₗ (hopfCoboundary1 k H f).zeta
          = ((TensorProduct.lid k k).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := H)).rTensor k) ∘ₗ
              ((Coalgebra.counit (R := k) (A := H)).lTensor H ∘ₗ
                (hopfCoboundary1 k H f).zeta) := by
            simp only [Φ, LinearMap.comp_assoc]
        _ = 0 := by
            rw [hc.lTensor_counit_comp_zeta, LinearMap.comp_zero]
    have hΦ_cf := congrArg (· ∘ₗ f) hΦ_c
    rw [hopfCoboundary1_zeta, LinearMap.comp_sub, LinearMap.comp_add] at hzero
    dsimp only [Φ] at hΦ_r hΦ_l hΦ_cf hzero
    simp only [LinearMap.comp_assoc] at hΦ_r hΦ_l hΦ_cf hzero
    rw [hΦ_r, hΦ_l, hΦ_cf, add_sub_cancel_right] at hzero
    exact hzero
  refine (eq_antipodeDeformDeriv_of_right (c := hopfCoboundary1 k H f)
    (T := f ∘ₗ S - S ∘ₗ f) ?_).symm
  have hcomm : S.lTensor H ∘ₗ f.rTensor H = f.rTensor H ∘ₗ S.lTensor H := by
    ext a b
    rfl
  have h1 :
      (f ∘ₗ S).lTensor H = f.lTensor H ∘ₗ S.lTensor H := by
    ext a b
    rfl
  have h2 :
      (S ∘ₗ f).lTensor H = S.lTensor H ∘ₗ f.lTensor H := by
    ext a b
    rfl
  have ht1 :
      (hopfCoboundary1 k H f).xi ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul =
        -(LinearMap.mul' k H ∘ₗ f.rTensor H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul) -
          LinearMap.mul' k H ∘ₗ f.lTensor H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul := by
    rw [hopfCoboundary1_xi, LinearMap.sub_comp, LinearMap.sub_comp]
    have hmul :
        (f ∘ₗ LinearMap.mul' k H) ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul = 0 := by
      calc (f ∘ₗ LinearMap.mul' k H) ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul
          = f ∘ₗ (LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul) :=
            LinearMap.comp_assoc _ _ _
        _ = (f ∘ₗ Algebra.linearMap k H) ∘ₗ Coalgebra.counit := by
            rw [HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.comp_assoc]
        _ = 0 := by rw [hf_alg, LinearMap.zero_comp]
    rw [hmul, zero_sub]
    simp only [LinearMap.comp_assoc]
  have ht2 :
      LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ (hopfCoboundary1 k H f).zeta =
        LinearMap.mul' k H ∘ₗ f.rTensor H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul +
          LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul := by
    rw [hopfCoboundary1_zeta, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.comp_add,
      LinearMap.comp_add]
    have hmul :
        LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul ∘ₗ f = 0 := by
      calc LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul ∘ₗ f
          = (LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul) ∘ₗ f := by
            simp only [LinearMap.comp_assoc]
        _ = Algebra.linearMap k H ∘ₗ (Coalgebra.counit (R := k) ∘ₗ f) := by
            rw [HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.comp_assoc]
        _ = 0 := by rw [hcf, LinearMap.comp_zero]
    rw [hmul, sub_zero, ← LinearMap.comp_assoc (h := S.lTensor H), hcomm]
    simp only [LinearMap.comp_assoc]
  have ht3 :
      LinearMap.mul' k H ∘ₗ (f ∘ₗ S - S ∘ₗ f).lTensor H ∘ₗ Coalgebra.comul =
        LinearMap.mul' k H ∘ₗ f.lTensor H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul -
          LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul := by
    rw [LinearMap.lTensor_sub, h1, h2, LinearMap.sub_comp, LinearMap.comp_sub]
    simp only [LinearMap.comp_assoc]
  rw [ht1, ht2, ht3]
  abel

end CoboundariesAndCohomology

section CohomologyGroups

/-- The `k`-submodule of Hopf algebra 2-cocycles `Z²_Hf(H, H)`. -/
def hopfTwoCocycles (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Submodule k (HopfTwoCochain k H) where
  carrier := {c | IsHopfTwoCocycle c}
  zero_mem' := isHopfTwoCocycle_zero
  add_mem' hc hd := isHopfTwoCocycle_add hc hd
  smul_mem' r _ hc := isHopfTwoCocycle_smul r hc

/-- The `k`-submodule of Hopf algebra 1-coboundaries `B¹_Hf(H, H)`. -/
def hopfTwoCoboundaries (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Submodule k (HopfTwoCochain k H) :=
  LinearMap.range (hopfCoboundary1 k H)

/-- The `k`-submodule of normalized Hopf algebra 2-cocycles `Ẑ²_Hf(H, H)`. -/
def normalizedHopfTwoCocycles (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Submodule k (HopfTwoCochain k H) where
  carrier := {c | IsNormalizedHopfTwoCocycle c}
  zero_mem' := ⟨isHopfTwoCocycle_zero, fun _ ↦ rfl, fun _ ↦ rfl, by simp, by simp⟩
  add_mem' {c d} hc hd :=
    ⟨isHopfTwoCocycle_add hc.1 hd.1,
      fun x ↦ by simp [hc.2.1 x, hd.2.1 x],
      fun x ↦ by simp [hc.2.2.1 x, hd.2.2.1 x],
      by simp [LinearMap.comp_add, hc.2.2.2.1, hd.2.2.2.1],
      by simp [LinearMap.comp_add, hc.2.2.2.2, hd.2.2.2.2]⟩
  smul_mem' r {c} hc :=
    ⟨isHopfTwoCocycle_smul r hc.1,
      fun x ↦ by simp [hc.2.1 x],
      fun x ↦ by simp [hc.2.2.1 x],
      by simp [LinearMap.comp_smul, hc.2.2.2.1],
      by simp [LinearMap.comp_smul, hc.2.2.2.2]⟩

/-- The `k`-submodule `B¹_Hf(H, H) ∩ Ẑ²_Hf(H, H)` of normalized Hopf 2-coboundaries inside
`normalizedHopfTwoCocycles k H`. -/
def normalizedHopfTwoCoboundaries (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Submodule k (normalizedHopfTwoCocycles k H) :=
  (hopfTwoCoboundaries k H).comap (normalizedHopfTwoCocycles k H).subtype

/-- The normalized second Hopf algebra cohomology group
`Ĥ²_Hf(H, H) := Ẑ²_Hf(H, H) / (B¹_Hf(H, H) ∩ Ẑ²_Hf(H, H))`. -/
abbrev NormalizedHopfH2 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :=
  normalizedHopfTwoCocycles k H ⧸ normalizedHopfTwoCoboundaries k H

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

theorem hopfTwoCoboundaries_le_hopfTwoCocycles :
    hopfTwoCoboundaries k H ≤ hopfTwoCocycles k H := by
  rintro _ ⟨f, rfl⟩
  exact isHopfTwoCocycle_hopfCoboundary1 f

@[simp]
theorem mem_hopfTwoCocycles_iff (c : HopfTwoCochain k H) :
    c ∈ hopfTwoCocycles k H ↔ IsHopfTwoCocycle c :=
  Iff.rfl

@[simp]
theorem mem_normalizedHopfTwoCocycles_iff (c : HopfTwoCochain k H) :
    c ∈ normalizedHopfTwoCocycles k H ↔ IsNormalizedHopfTwoCocycle c :=
  Iff.rfl

@[simp]
theorem mem_normalizedHopfTwoCoboundaries_iff (c : normalizedHopfTwoCocycles k H) :
    c ∈ normalizedHopfTwoCoboundaries k H ↔ ∃ f : H →ₗ[k] H, hopfCoboundary1 k H f = c :=
  Iff.rfl

end CohomologyGroups

end Papers.arxiv_2305_04173
