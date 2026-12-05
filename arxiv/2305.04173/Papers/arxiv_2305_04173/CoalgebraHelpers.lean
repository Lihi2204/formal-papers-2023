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

public import Papers.arxiv_2305_04173.BraidedAlgebra
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Linearization and Sweedler Coalgebra Contraction Helpers

This module provides reusable `Finsupp` tensor-product linearization helpers and Sweedler-free
multilinear coalgebra/antipode contraction lemmas over a commutative ring `k` used across the
Hopf algebra and braided Frobenius algebra constructions in Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v3`), under standard Lean axioms.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section FinsuppHelpers

/-- Lift a two-argument map `α → β → M` into a `k`-linear map
`(α →₀ k) ⊗[k] (β →₀ k) →ₗ[k] M`. -/
noncomputable def finsuppTensorLift {k α β M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (f : α → β → M) :
    ((α →₀ k) ⊗[k] (β →₀ k)) →ₗ[k] M :=
  TensorProduct.lift
    (Finsupp.llift (S := k) (M := (β →₀ k) →ₗ[k] M) (R := k) (X := α)
      (fun a ↦ Finsupp.llift (S := k) (M := M) (R := k) (X := β) (f a)))

@[simp]
theorem finsuppTensorLift_single {k α β M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (f : α → β → M) (a : α) (b : β) :
    finsuppTensorLift f (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single b 1) = f a b := by
  simp [finsuppTensorLift]

/-- Extensionality for `k`-linear maps out of `(α →₀ k) ⊗[k] (β →₀ k)` on basis tensors. -/
theorem finsupp_tensor_ext {k α β M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] {φ ψ : ((α →₀ k) ⊗[k] (β →₀ k)) →ₗ[k] M}
    (h : ∀ (a : α) (b : β),
      φ (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single b 1) =
        ψ (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single b 1)) :
    φ = ψ := by
  ext a b
  exact h a b

/-- Extensionality for `k`-linear maps out of `T3 k (α →₀ k)` on basis triple tensors. -/
theorem finsupp_tensor3_ext {k α M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] {φ ψ : T3 k (α →₀ k) →ₗ[k] M}
    (h : ∀ (a b c : α),
      φ ((Finsupp.single a 1 ⊗ₜ[k] Finsupp.single b 1) ⊗ₜ[k] Finsupp.single c 1) =
        ψ ((Finsupp.single a 1 ⊗ₜ[k] Finsupp.single b 1) ⊗ₜ[k] Finsupp.single c 1)) :
    φ = ψ := by
  apply ext3
  intro x y z
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [TensorProduct.add_tmul, map_add, hx₁, hx₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy₁, hy₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => simp only [TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | single c t =>
        have hr : Finsupp.single a r = r • Finsupp.single a (1 : k) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hs : Finsupp.single b s = s • Finsupp.single b (1 : k) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have ht : Finsupp.single c t = t • Finsupp.single c (1 : k) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hr, hs, ht]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, h a b c]

private noncomputable def finsuppPairCoeff {k α : Type*} [CommRing k] (a₀ b₀ : α) :
    T2 k (α →₀ k) →ₗ[k] k :=
  finsuppTensorLift (fun a b ↦
    @ite _ (a = a₀ ∧ b = b₀) (Classical.propDecidable _) (1 : k) (0 : k))

/-- Basis simple tensors `single a 1 ⊗ₜ single b 1` in `T2 k (α →₀ k)` are injective in `(a, b)`
over any nontrivial commutative ring `k`. -/
theorem single_tmul_single_inj {k α : Type*} [CommRing k] [Nontrivial k]
    {a₁ b₁ a₂ b₂ : α}
    (h : (Finsupp.single a₁ (1 : k) ⊗ₜ[k] Finsupp.single b₁ (1 : k)) =
      (Finsupp.single a₂ (1 : k) ⊗ₜ[k] Finsupp.single b₂ (1 : k))) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congr_arg (finsuppPairCoeff a₁ b₁) h
  by_contra hne
  have hL :
      finsuppPairCoeff a₁ b₁ (Finsupp.single a₁ (1 : k) ⊗ₜ[k] Finsupp.single b₁ (1 : k)) = 1 := by
    simp only [finsuppPairCoeff, finsuppTensorLift_single]
    split_ifs with h'
    · rfl
    · exact False.elim (h' ⟨True.intro, True.intro⟩)
  have hR :
      finsuppPairCoeff a₁ b₁ (Finsupp.single a₂ (1 : k) ⊗ₜ[k] Finsupp.single b₂ (1 : k)) = 0 := by
    simp only [finsuppPairCoeff, finsuppTensorLift_single]
    split_ifs with h'
    · exact False.elim (hne ⟨h'.1.symm, h'.2.symm⟩)
    · rfl
  rw [hL, hR] at h1
  exact one_ne_zero h1

end FinsuppHelpers

section CoalgebraSweedlerHelpers

open Coalgebra

/-- Construct a curried `k`-trilinear map `A →ₗ[k] B →ₗ[k] C →ₗ[k] M` from componentwise
additivity and scalar-multiplication proofs. -/
def mkTrilinear {k A B C M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid C] [Module k C] [AddCommMonoid M] [Module k M]
    (f : A → B → C → M)
    (hadd₁ : ∀ a₁ a₂ b c, f (a₁ + a₂) b c = f a₁ b c + f a₂ b c)
    (hsmul₁ : ∀ (r : k) a b c, f (r • a) b c = r • f a b c)
    (hadd₂ : ∀ a b₁ b₂ c, f a (b₁ + b₂) c = f a b₁ c + f a b₂ c)
    (hsmul₂ : ∀ (r : k) a b c, f a (r • b) c = r • f a b c)
    (hadd₃ : ∀ a b c₁ c₂, f a b (c₁ + c₂) = f a b c₁ + f a b c₂)
    (hsmul₃ : ∀ (r : k) a b c, f a b (r • c) = r • f a b c) :
    A →ₗ[k] B →ₗ[k] C →ₗ[k] M where
  toFun a := LinearMap.mk₂ k (f a) (hadd₂ a) (fun (r : k) b c ↦ hsmul₂ r a b c)
    (hadd₃ a) (fun (r : k) b c ↦ hsmul₃ r a b c)
  map_add' a₁ a₂ := by ext b c; exact hadd₁ a₁ a₂ b c
  map_smul' r a := by ext b c; exact hsmul₁ r a b c

@[simp]
theorem mkTrilinear_apply {k A B C M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid C] [Module k C] [AddCommMonoid M] [Module k M]
    (f : A → B → C → M)
    (h1 : ∀ a₁ a₂ b c, f (a₁ + a₂) b c = f a₁ b c + f a₂ b c)
    (h2 : ∀ (r : k) a b c, f (r • a) b c = r • f a b c)
    (h3 : ∀ a b₁ b₂ c, f a (b₁ + b₂) c = f a b₁ c + f a b₂ c)
    (h4 : ∀ (r : k) a b c, f a (r • b) c = r • f a b c)
    (h5 : ∀ a b c₁ c₂, f a b (c₁ + c₂) = f a b c₁ + f a b c₂)
    (h6 : ∀ (r : k) a b c, f a b (r • c) = r • f a b c)
    (a : A) (b : B) (c : C) :
    mkTrilinear f h1 h2 h3 h4 h5 h6 a b c = f a b c :=
  rfl

/-- Construct a curried `k`-quadrilinear map `A →ₗ[k] B →ₗ[k] C →ₗ[k] D →ₗ[k] M` from
componentwise additivity and scalar-multiplication proofs. -/
def mkQuadrilinear {k A B C D M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid C] [Module k C] [AddCommMonoid D] [Module k D]
    [AddCommMonoid M] [Module k M]
    (f : A → B → C → D → M)
    (hadd₁ : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (hsmul₁ : ∀ (r : k) a b c d, f (r • a) b c d = r • f a b c d)
    (hadd₂ : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (hsmul₂ : ∀ (r : k) a b c d, f a (r • b) c d = r • f a b c d)
    (hadd₃ : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (hsmul₃ : ∀ (r : k) a b c d, f a b (r • c) d = r • f a b c d)
    (hadd₄ : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (hsmul₄ : ∀ (r : k) a b c d, f a b c (r • d) = r • f a b c d) :
    A →ₗ[k] B →ₗ[k] C →ₗ[k] D →ₗ[k] M where
  toFun a := mkTrilinear (f a) (hadd₂ a) (fun (r : k) b c d ↦ hsmul₂ r a b c d)
    (hadd₃ a) (fun (r : k) b c d ↦ hsmul₃ r a b c d)
    (hadd₄ a) (fun (r : k) b c d ↦ hsmul₄ r a b c d)
  map_add' a₁ a₂ := by ext b c d; exact hadd₁ a₁ a₂ b c d
  map_smul' r a := by ext b c d; exact hsmul₁ r a b c d

@[simp]
theorem mkQuadrilinear_apply {k A B C D M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid C] [Module k C] [AddCommMonoid D] [Module k D]
    [AddCommMonoid M] [Module k M]
    (f : A → B → C → D → M)
    (h1 : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (h2 : ∀ (r : k) a b c d, f (r • a) b c d = r • f a b c d)
    (h3 : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (h4 : ∀ (r : k) a b c d, f a (r • b) c d = r • f a b c d)
    (h5 : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (h6 : ∀ (r : k) a b c d, f a b (r • c) d = r • f a b c d)
    (h7 : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (h8 : ∀ (r : k) a b c d, f a b c (r • d) = r • f a b c d)
    (a : A) (b : B) (c : C) (d : D) :
    mkQuadrilinear f h1 h2 h3 h4 h5 h6 h7 h8 a b c d = f a b c d :=
  rfl

/-- Contract a `k`-bilinear map `H →ₗ[k] H →ₗ[k] M` against comultiplication `Δ : H →ₗ[k] H ⊗ H`. -/
def comulLift {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f : H →ₗ[k] H →ₗ[k] M) : H →ₗ[k] M :=
  TensorProduct.lift f ∘ₗ Coalgebra.comul

@[simp]
theorem comulLift_apply {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f : H →ₗ[k] H →ₗ[k] M) (a : H) :
    comulLift f a = TensorProduct.lift f (Coalgebra.comul a) :=
  rfl

theorem comulLift_eq_sum {k H M ι : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f : H →ₗ[k] H →ₗ[k] M) {a : H} (r : Coalgebra.Repr k a ι) :
    comulLift f a = ∑ i ∈ r.index, f (r.left i) (r.right i) := by
  rw [comulLift_apply, ← r.eq, map_sum]
  simp

@[simp]
theorem comulLift_add {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M] (g₁ g₂ : H →ₗ[k] H →ₗ[k] M) :
    comulLift (g₁ + g₂) = comulLift g₁ + comulLift g₂ := by
  ext x
  simp only [comulLift_apply, LinearMap.add_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_assoc, add_left_comm]

@[simp]
theorem comulLift_smul {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M] (r : k) (g : H →ₗ[k] H →ₗ[k] M) :
    comulLift (r • g) = r • comulLift g := by
  ext x
  simp only [comulLift_apply, LinearMap.smul_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- Parameterized comultiplication contraction in the second and third arguments of
`A →ₗ[k] H →ₗ[k] H →ₗ[k] M`. -/
def comulLift₂ {k A H M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f : A →ₗ[k] H →ₗ[k] H →ₗ[k] M) : A →ₗ[k] H →ₗ[k] M where
  toFun a := comulLift (f a)
  map_add' a₁ a₂ := by rw [map_add, comulLift_add]
  map_smul' r a := by rw [map_smul, comulLift_smul]; rfl

@[simp]
theorem comulLift₂_apply {k A H M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f : A →ₗ[k] H →ₗ[k] H →ₗ[k] M) (a : A) (x : H) :
    comulLift₂ f a x = comulLift (f a) x :=
  rfl

@[simp]
theorem comulLift₂_add {k A H M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (g₁ g₂ : A →ₗ[k] H →ₗ[k] H →ₗ[k] M) :
    comulLift₂ (g₁ + g₂) = comulLift₂ g₁ + comulLift₂ g₂ := by
  ext a x
  simp only [LinearMap.add_apply, comulLift₂_apply, comulLift_add]

@[simp]
theorem comulLift₂_smul {k A H M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (r : k) (g : A →ₗ[k] H →ₗ[k] H →ₗ[k] M) :
    comulLift₂ (r • g) = r • comulLift₂ g := by
  ext a x
  simp only [LinearMap.smul_apply, comulLift₂_apply, comulLift_smul]

/-- Parameterized comultiplication contraction in the third and fourth arguments of
`A →ₗ[k] B →ₗ[k] H →ₗ[k] H →ₗ[k] M`. -/
def comulLift₃ {k A B H M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (f : A →ₗ[k] B →ₗ[k] H →ₗ[k] H →ₗ[k] M) : A →ₗ[k] B →ₗ[k] H →ₗ[k] M where
  toFun a := comulLift₂ (f a)
  map_add' a₁ a₂ := by rw [map_add, comulLift₂_add]
  map_smul' r a := by rw [map_smul, comulLift₂_smul]; rfl

@[simp]
theorem comulLift₃_apply {k A B H M : Type*} [CommRing k]
    [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (f : A →ₗ[k] B →ₗ[k] H →ₗ[k] H →ₗ[k] M) (a : A) (b : B) (x : H) :
    comulLift₃ f a b x = comulLift (f a b) x :=
  rfl

/-- Iterated comultiplication contraction `(1 ⊗ Δ) ∘ Δ` of a trilinear map
`H →ₗ[k] H →ₗ[k] H →ₗ[k] M`. -/
def comul3Lift {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) : H →ₗ[k] M :=
  comulLift (comulLift₂ f)

@[simp]
theorem comul3Lift_add {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (f₁ f₂ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) :
    comul3Lift (f₁ + f₂) = comul3Lift f₁ + comul3Lift f₂ := by
  simp [comul3Lift]

@[simp]
theorem comul3Lift_smul {k H M : Type*} [CommRing k] [AddCommMonoid H] [Module k H]
    [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (r : k) (f : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) :
    comul3Lift (r • f) = r • comul3Lift f := by
  simp [comul3Lift]

theorem sum_trilinear_coassoc {k H M ι : Type*} {κ Λ : ι → Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (Φ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) (a : H) (repr : Coalgebra.Repr k a ι)
    (a₁ : (i : ι) → Coalgebra.Repr k (repr.left i) (κ i))
    (a₂ : (i : ι) → Coalgebra.Repr k (repr.right i) (Λ i)) :
    (∑ i ∈ repr.index, ∑ j ∈ (a₁ i).index,
      Φ ((a₁ i).left j) ((a₁ i).right j) (repr.right i)) =
    (∑ i ∈ repr.index, ∑ j ∈ (a₂ i).index,
      Φ (repr.left i) ((a₂ i).left j) ((a₂ i).right j)) := by
  let liftΦ : (H ⊗[k] (H ⊗[k] H)) →ₗ[k] M :=
    TensorProduct.lift
      ({ toFun := fun x ↦ TensorProduct.lift (Φ x)
         map_add' := fun x₁ x₂ ↦ by ext y z; simp
         map_smul' := fun c x ↦ by ext y z; simp } : H →ₗ[k] (H ⊗[k] H) →ₗ[k] M)
  have h := congr_arg liftΦ (Coalgebra.sum_tmul_tmul_eq repr a₁ a₂)
  simpa only [map_sum, liftΦ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk] using h

theorem comul3Lift_eq_sum_right {k H M ι : Type*} {κ : ι → Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (f : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) {a : H}
    (r : Coalgebra.Repr k a ι) (r₂ : ∀ i, Coalgebra.Repr k (r.right i) (κ i)) :
    comul3Lift f a =
      ∑ i ∈ r.index, ∑ j ∈ (r₂ i).index, f (r.left i) ((r₂ i).left j) ((r₂ i).right j) := by
  rw [comul3Lift, comulLift_eq_sum _ r]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact comulLift_eq_sum (f (r.left i)) (r₂ i)

theorem comul3Lift_eq_sum_left {k H M ι : Type*} {κ : ι → Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (f : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) {a : H}
    (r : Coalgebra.Repr k a ι) (r₁ : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    comul3Lift f a =
      ∑ i ∈ r.index, ∑ j ∈ (r₁ i).index, f ((r₁ i).left j) ((r₁ i).right j) (r.right i) := by
  rw [comul3Lift_eq_sum_right f r (fun i ↦ ℛ k (r.right i))]
  exact (sum_trilinear_coassoc f a r r₁ (fun i ↦ ℛ k (r.right i))).symm

theorem sum_four_leg_reassoc {k H M ι : Type*} {κ Λ : ι → Type*}
    {μ : ∀ i, Λ i → Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (G : H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] M) (w : H)
    (rw : Coalgebra.Repr k w ι)
    (rp : ∀ i, Coalgebra.Repr k (rw.left i) (κ i))
    (rq : ∀ i, Coalgebra.Repr k (rw.right i) (Λ i))
    (rq₁ : ∀ i j, Coalgebra.Repr k ((rq i).left j) (μ i j)) :
    (∑ i ∈ rw.index, ∑ d ∈ (rp i).index, ∑ f ∈ (rq i).index,
      G ((rp i).left d) ((rp i).right d) ((rq i).left f) ((rq i).right f)) =
    (∑ i ∈ rw.index, ∑ f ∈ (rq i).index, ∑ h ∈ (rq₁ i f).index,
      G (rw.left i) ((rq₁ i f).left h) ((rq₁ i f).right h) ((rq i).right f)) := by
  let Φ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M := comulLift₃ G
  have h1 :
      (∑ i ∈ rw.index, ∑ d ∈ (rp i).index, ∑ f ∈ (rq i).index,
        G ((rp i).left d) ((rp i).right d) ((rq i).left f) ((rq i).right f)) =
      ∑ i ∈ rw.index, ∑ d ∈ (rp i).index, Φ ((rp i).left d) ((rp i).right d) (rw.right i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    exact (comulLift_eq_sum (G ((rp i).left d) ((rp i).right d)) (rq i)).symm
  rw [h1, sum_trilinear_coassoc Φ w rw rp rq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let rq₂ := fun f ↦ ℛ k ((rq i).right f)
  have h2 :
      (∑ f ∈ (rq i).index, Φ (rw.left i) ((rq i).left f) ((rq i).right f)) =
      ∑ f ∈ (rq i).index, ∑ h ∈ (rq₂ f).index,
        G (rw.left i) ((rq i).left f) ((rq₂ f).left h) ((rq₂ f).right h) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact comulLift_eq_sum (G (rw.left i) ((rq i).left f)) (rq₂ f)
  rw [h2]
  exact (sum_trilinear_coassoc (G (rw.left i)) (rw.right i) (rq i) (rq₁ i) rq₂).symm

theorem sum_counit_smul_left {k H M ι : Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (Ψ : H →ₗ[k] M) (a : H) (repr : Coalgebra.Repr k a ι) :
    (∑ i ∈ repr.index, Coalgebra.counit (R := k) (repr.left i) • Ψ (repr.right i)) =
      Ψ a := by
  have h := congr_arg Ψ (Coalgebra.sum_counit_smul repr)
  simpa only [map_sum, map_smul] using h

theorem sum_counit_smul_right {k H M ι : Type*}
    [CommRing k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [AddCommMonoid M] [Module k M]
    (Ψ : H →ₗ[k] M) (a : H) (repr : Coalgebra.Repr k a ι) :
    (∑ i ∈ repr.index, Coalgebra.counit (R := k) (repr.right i) • Ψ (repr.left i)) =
      Ψ a := by
  have h0 :
      (∑ i ∈ repr.index, Coalgebra.counit (R := k) (repr.right i) • repr.left i) = a := by
    simpa only [map_sum, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, TensorProduct.lift.tmul, LinearMap.lsmul_apply, one_smul] using
      congr_arg
        (TensorProduct.lift (LinearMap.lsmul k H) ∘ₗ (TensorProduct.comm k H k).toLinearMap)
        (Coalgebra.sum_tmul_counit_eq repr)
  have h := congr_arg Ψ h0
  simpa only [map_sum, map_smul] using h

theorem sum_contract_23 {k H M ι : Type*} {κ : ι → Type*}
    [CommRing k] [Ring H] [Module k H] [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (β : H →ₗ[k] H →ₗ[k] H)
    (hβ : ∀ a : H,
      TensorProduct.lift β (Coalgebra.comul a) = Coalgebra.counit (R := k) a • (1 : H))
    (H2 : H →ₗ[k] H →ₗ[k] M) (u : H)
    (ru : Coalgebra.Repr k u ι)
    (ru₁ : ∀ i, Coalgebra.Repr k (ru.left i) (κ i)) :
    (∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index,
      H2 ((ru₁ i).left j) (β ((ru₁ i).right j) (ru.right i))) =
    H2 u 1 := by
  let Φ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M :=
    mkTrilinear (fun x y z ↦ H2 x (β y z))
      (fun x₁ x₂ y z ↦ by simp) (fun r x y z ↦ by simp)
      (fun x y₁ y₂ z ↦ by simp) (fun r x y z ↦ by simp)
      (fun x y z₁ z₂ ↦ by simp) (fun r x y z ↦ by simp)
  let ru₂ (i : ι) := ℛ k (ru.right i)
  have hco := sum_trilinear_coassoc Φ u ru ru₁ ru₂
  change (∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index,
    Φ ((ru₁ i).left j) ((ru₁ i).right j) (ru.right i)) = H2 u 1
  rw [hco]
  have hinner : ∀ i ∈ ru.index,
      (∑ j ∈ (ru₂ i).index, Φ (ru.left i) ((ru₂ i).left j) ((ru₂ i).right j)) =
        Coalgebra.counit (R := k) (ru.right i) • H2 (ru.left i) 1 := by
    intro i _
    have hsum :
        (∑ j ∈ (ru₂ i).index, β ((ru₂ i).left j) ((ru₂ i).right j)) =
          Coalgebra.counit (R := k) (ru.right i) • (1 : H) := by
      simpa only [← (ru₂ i).eq, map_sum, TensorProduct.lift.tmul] using hβ (ru.right i)
    change (∑ j ∈ (ru₂ i).index, H2 (ru.left i) (β ((ru₂ i).left j) ((ru₂ i).right j))) =
      Coalgebra.counit (R := k) (ru.right i) • H2 (ru.left i) 1
    rw [← map_sum, hsum, map_smul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_counit_smul_right (H2.flip 1) u ru

theorem sum_contract_12 {k H M ι : Type*} {κ : ι → Type*}
    [CommRing k] [Ring H] [Module k H] [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (β : H →ₗ[k] H →ₗ[k] H)
    (hβ : ∀ a : H,
      TensorProduct.lift β (Coalgebra.comul a) = Coalgebra.counit (R := k) a • (1 : H))
    (H2 : H →ₗ[k] H →ₗ[k] M) (u : H)
    (ru : Coalgebra.Repr k u ι)
    (ru₂ : ∀ i, Coalgebra.Repr k (ru.right i) (κ i)) :
    (∑ i ∈ ru.index, ∑ j ∈ (ru₂ i).index,
      H2 (β (ru.left i) ((ru₂ i).left j)) ((ru₂ i).right j)) =
    H2 1 u := by
  let Φ : H →ₗ[k] H →ₗ[k] H →ₗ[k] M :=
    mkTrilinear (fun x y z ↦ H2 (β x y) z)
      (fun x₁ x₂ y z ↦ by simp) (fun r x y z ↦ by simp)
      (fun x y₁ y₂ z ↦ by simp) (fun r x y z ↦ by simp)
      (fun x y z₁ z₂ ↦ by simp) (fun r x y z ↦ by simp)
  let ru₁ (i : ι) := ℛ k (ru.left i)
  have hco := (sum_trilinear_coassoc Φ u ru ru₁ ru₂).symm
  change (∑ i ∈ ru.index, ∑ j ∈ (ru₂ i).index,
    Φ (ru.left i) ((ru₂ i).left j) ((ru₂ i).right j)) = H2 1 u
  rw [hco]
  have hinner : ∀ i ∈ ru.index,
      (∑ j ∈ (ru₁ i).index, Φ ((ru₁ i).left j) ((ru₁ i).right j) (ru.right i)) =
        Coalgebra.counit (R := k) (ru.left i) • H2 1 (ru.right i) := by
    intro i _
    have hsum :
        (∑ j ∈ (ru₁ i).index, β ((ru₁ i).left j) ((ru₁ i).right j)) =
          Coalgebra.counit (R := k) (ru.left i) • (1 : H) := by
      simpa only [← (ru₁ i).eq, map_sum, TensorProduct.lift.tmul] using hβ (ru.left i)
    change (∑ j ∈ (ru₁ i).index, H2.flip (ru.right i) (β ((ru₁ i).left j) ((ru₁ i).right j))) =
      Coalgebra.counit (R := k) (ru.left i) • H2.flip (ru.right i) 1
    rw [← map_sum, hsum, map_smul, LinearMap.flip_apply]
  rw [Finset.sum_congr rfl hinner]
  exact sum_counit_smul_left (H2 1) u ru

theorem sum_contract_middle_pair {k H M ι : Type*} {κ Λ : ι → Type*}
    [CommRing k] [Ring H] [Module k H] [Coalgebra k H] [AddCommMonoid M] [Module k M]
    (β : H →ₗ[k] H →ₗ[k] H)
    (hβ : ∀ a : H,
      TensorProduct.lift β (Coalgebra.comul a) = Coalgebra.counit (R := k) a • (1 : H))
    (H3 : H →ₗ[k] H →ₗ[k] H →ₗ[k] M) (u : H)
    (ru : Coalgebra.Repr k u ι)
    (ru₁ : ∀ i, Coalgebra.Repr k (ru.left i) (κ i))
    (ru₂ : ∀ i, Coalgebra.Repr k (ru.right i) (Λ i)) :
    (∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index, ∑ l ∈ (ru₂ i).index,
      H3 ((ru₁ i).left j) (β ((ru₁ i).right j) ((ru₂ i).left l)) ((ru₂ i).right l)) =
    ∑ i ∈ ru.index, H3 (ru.left i) 1 (ru.right i) := by
  let raw : H →ₗ[k] H →ₗ[k] H →ₗ[k] H →ₗ[k] M :=
    mkQuadrilinear (fun x y c d ↦ H3 x (β y c) d)
      (fun x₁ x₂ y c d ↦ by simp) (fun r x y c d ↦ by simp)
      (fun x y₁ y₂ c d ↦ by simp) (fun r x y c d ↦ by simp)
      (fun x y c₁ c₂ d ↦ by simp) (fun r x y c d ↦ by simp)
      (fun x y c d₁ d₂ ↦ by simp) (fun r x y c d ↦ by simp)
  let stepR : H →ₗ[k] H →ₗ[k] H →ₗ[k] M := comulLift₃ raw
  have hstepR : ∀ i ∈ ru.index, ∀ x y,
      stepR x y (ru.right i) =
        ∑ l ∈ (ru₂ i).index, H3 x (β y ((ru₂ i).left l)) ((ru₂ i).right l) := by
    intro i _ x y
    exact comulLift_eq_sum (raw x y) (ru₂ i)
  have h1 :
      (∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index, ∑ l ∈ (ru₂ i).index,
        H3 ((ru₁ i).left j) (β ((ru₁ i).right j) ((ru₂ i).left l)) ((ru₂ i).right l)) =
      ∑ i ∈ ru.index, ∑ j ∈ (ru₁ i).index,
        stepR ((ru₁ i).left j) ((ru₁ i).right j) (ru.right i) := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (hstepR i hi _ _).symm
  rw [h1, sum_trilinear_coassoc stepR u ru ru₁ ru₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL :
      (∑ j ∈ (ru₂ i).index, stepR (ru.left i) ((ru₂ i).left j) ((ru₂ i).right j)) =
      ∑ j ∈ (ru₂ i).index, ∑ l ∈ (ℛ k ((ru₂ i).right j)).index,
        H3 (ru.left i) (β ((ru₂ i).left j) ((ℛ k ((ru₂ i).right j)).left l))
          ((ℛ k ((ru₂ i).right j)).right l) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact comulLift_eq_sum (raw (ru.left i) ((ru₂ i).left j)) (ℛ k ((ru₂ i).right j))
  rw [hL]
  exact sum_contract_12 β hβ (H3 (ru.left i)) (ru.right i) (ru₂ i)
    (fun j ↦ ℛ k ((ru₂ i).right j))

/-- Left antipode-multiplication bilinear pairing `(x, y) ↦ S(x) * y`. -/
def betaSMul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H →ₗ[k] H →ₗ[k] H :=
  LinearMap.mk₂ k (fun x y ↦ HopfAlgebra.antipode k x * y)
    (fun x₁ x₂ y ↦ by simp [map_add, add_mul])
    (fun r x y ↦ by simp [map_smul])
    (fun x y₁ y₂ ↦ by simp [mul_add])
    (fun r x y ↦ by simp)

@[simp]
theorem betaSMul_apply (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] (x y : H) :
    betaSMul k H x y = HopfAlgebra.antipode k x * y :=
  rfl

theorem lift_betaSMul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] (a : H) :
    TensorProduct.lift (betaSMul k H) (Coalgebra.comul a) =
      Coalgebra.counit (R := k) a • (1 : H) := by
  simpa only [← (ℛ k a).eq, map_sum, TensorProduct.lift.tmul, betaSMul_apply] using
    HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k a)

/-- Right multiplication-antipode bilinear pairing `(x, y) ↦ x * S(y)`. -/
def betaMulS (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H →ₗ[k] H →ₗ[k] H :=
  LinearMap.mk₂ k (fun x y ↦ x * HopfAlgebra.antipode k y)
    (fun x₁ x₂ y ↦ by simp [add_mul])
    (fun r x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp [map_add, mul_add])
    (fun r x y ↦ by simp [map_smul])

@[simp]
theorem betaMulS_apply (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] (x y : H) :
    betaMulS k H x y = x * HopfAlgebra.antipode k y :=
  rfl

theorem lift_betaMulS (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] (a : H) :
    TensorProduct.lift (betaMulS k H) (Coalgebra.comul a) =
      Coalgebra.counit (R := k) a • (1 : H) := by
  simpa only [← (ℛ k a).eq, map_sum, TensorProduct.lift.tmul, betaMulS_apply] using
    HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k a)

private theorem antipode_injective_of_inv {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) :
    Function.Injective (HopfAlgebra.antipode k : H → H) := by
  intro x y hxy
  have h := congr_arg SInv hxy
  have hx : SInv (HopfAlgebra.antipode k x) = x := LinearMap.congr_fun hSL x
  have hy : SInv (HopfAlgebra.antipode k y) = y := LinearMap.congr_fun hSL y
  rwa [hx, hy] at h

/-- Inverse-antipode bilinear pairing `(x, y) ↦ SInv(y) * x`. -/
def betaSInvMul (k H : Type*) [CommRing k] [Ring H] [Algebra k H] (SInv : H →ₗ[k] H) :
    H →ₗ[k] H →ₗ[k] H :=
  LinearMap.mk₂ k (fun x y ↦ SInv y * x)
    (fun x₁ x₂ y ↦ by simp [mul_add])
    (fun r x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp [map_add, add_mul])
    (fun r x y ↦ by simp [map_smul])

@[simp]
theorem betaSInvMul_apply (k H : Type*) [CommRing k] [Ring H] [Algebra k H]
    (SInv : H →ₗ[k] H) (x y : H) :
    betaSInvMul k H SInv x y = SInv y * x :=
  rfl

theorem lift_betaSInvMul (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) (a : H) :
    TensorProduct.lift (betaSInvMul k H SInv) (Coalgebra.comul a) =
      Coalgebra.counit (R := k) a • (1 : H) := by
  apply antipode_injective_of_inv SInv hSL
  have hSR' : ∀ u, HopfAlgebra.antipode k (SInv u) = u := LinearMap.congr_fun hSR
  have hsum :
      HopfAlgebra.antipode k (TensorProduct.lift (betaSInvMul k H SInv) (Coalgebra.comul a)) =
        ∑ i ∈ (ℛ k a).index,
          HopfAlgebra.antipode k ((ℛ k a).left i) * (ℛ k a).right i := by
    rw [← (ℛ k a).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [HopfAlgebra.antipode_mul_antidistrib, hSR']
  rw [hsum, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k a), map_smul, HopfAlgebra.antipode_one]

/-- Inverse-antipode bilinear pairing `(x, y) ↦ y * SInv(x)`. -/
def betaMulSInv (k H : Type*) [CommRing k] [Ring H] [Algebra k H] (SInv : H →ₗ[k] H) :
    H →ₗ[k] H →ₗ[k] H :=
  LinearMap.mk₂ k (fun x y ↦ y * SInv x)
    (fun x₁ x₂ y ↦ by simp [map_add, mul_add])
    (fun r x y ↦ by simp [map_smul])
    (fun x y₁ y₂ ↦ by simp [add_mul])
    (fun r x y ↦ by simp)

@[simp]
theorem betaMulSInv_apply (k H : Type*) [CommRing k] [Ring H] [Algebra k H]
    (SInv : H →ₗ[k] H) (x y : H) :
    betaMulSInv k H SInv x y = y * SInv x :=
  rfl

theorem lift_betaMulSInv (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (SInv : H →ₗ[k] H) (hSR : HopfAlgebra.antipode k ∘ₗ SInv = LinearMap.id)
    (hSL : SInv ∘ₗ HopfAlgebra.antipode k = LinearMap.id) (a : H) :
    TensorProduct.lift (betaMulSInv k H SInv) (Coalgebra.comul a) =
      Coalgebra.counit (R := k) a • (1 : H) := by
  apply antipode_injective_of_inv SInv hSL
  have hSR' : ∀ u, HopfAlgebra.antipode k (SInv u) = u := LinearMap.congr_fun hSR
  have hsum :
      HopfAlgebra.antipode k (TensorProduct.lift (betaMulSInv k H SInv) (Coalgebra.comul a)) =
        ∑ i ∈ (ℛ k a).index,
          (ℛ k a).left i * HopfAlgebra.antipode k ((ℛ k a).right i) := by
    rw [← (ℛ k a).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [HopfAlgebra.antipode_mul_antidistrib, hSR']
  rw [hsum, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k a), map_smul, HopfAlgebra.antipode_one]

/-- Sweedler representation of `S(a)` induced by a representation of `a`:
`Δ(S(a)) = ∑ S(a⁽²⁾) ⊗ S(a⁽¹⁾)`. -/
def reprAntipode {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {a : H} (r : Coalgebra.Repr k a ι) :
    Coalgebra.Repr k (HopfAlgebra.antipode k a) ι where
  index := r.index
  left i := HopfAlgebra.antipode k (r.right i)
  right i := HopfAlgebra.antipode k (r.left i)
  eq := by
    have h := congr_arg (fun f : H →ₗ[k] H ⊗[k] H ↦ f a)
      (TauCeti.HopfAlgebra.antipode_comul_antidistrib (R := k) (C := H))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h
    rw [← r.eq] at h
    simpa using h.symm

@[simp]
theorem reprAntipode_index {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {a : H} (r : Coalgebra.Repr k a ι) :
    (reprAntipode r).index = r.index :=
  rfl

@[simp]
theorem reprAntipode_left {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {a : H} (r : Coalgebra.Repr k a ι) (i : ι) :
    (reprAntipode r).left i = HopfAlgebra.antipode k (r.right i) :=
  rfl

@[simp]
theorem reprAntipode_right {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {a : H} (r : Coalgebra.Repr k a ι) (i : ι) :
    (reprAntipode r).right i = HopfAlgebra.antipode k (r.left i) :=
  rfl

/-- Flipped Sweedler representation of `a` under cocommutativity `τ ∘ Δ = Δ`. -/
def reprComm {k X ι : Type*} [CommRing k] [AddCommMonoid X] [Module k X]
    [Coalgebra k X]
    (hCocomm : (TensorProduct.comm k X X).toLinearMap ∘ₗ Coalgebra.comul = Coalgebra.comul)
    {a : X} (r : Coalgebra.Repr k a ι) : Coalgebra.Repr k a ι where
  index := r.index
  left i := r.right i
  right i := r.left i
  eq := by
    have h := congr_arg (fun f : X →ₗ[k] X ⊗[k] X ↦ f a) hCocomm
    change (TensorProduct.comm k X X) (Coalgebra.comul a) = Coalgebra.comul a at h
    nth_rw 1 [← r.eq] at h
    simpa using h

@[simp]
theorem reprComm_index {k X ι : Type*} [CommRing k] [AddCommMonoid X] [Module k X]
    [Coalgebra k X]
    (hCocomm : (TensorProduct.comm k X X).toLinearMap ∘ₗ Coalgebra.comul = Coalgebra.comul)
    {a : X} (r : Coalgebra.Repr k a ι) :
    (reprComm hCocomm r).index = r.index :=
  rfl

@[simp]
theorem reprComm_left {k X ι : Type*} [CommRing k] [AddCommMonoid X] [Module k X]
    [Coalgebra k X]
    (hCocomm : (TensorProduct.comm k X X).toLinearMap ∘ₗ Coalgebra.comul = Coalgebra.comul)
    {a : X} (r : Coalgebra.Repr k a ι) (i : ι) :
    (reprComm hCocomm r).left i = r.right i :=
  rfl

@[simp]
theorem reprComm_right {k X ι : Type*} [CommRing k] [AddCommMonoid X] [Module k X]
    [Coalgebra k X]
    (hCocomm : (TensorProduct.comm k X X).toLinearMap ∘ₗ Coalgebra.comul = Coalgebra.comul)
    {a : X} (r : Coalgebra.Repr k a ι) (i : ι) :
    (reprComm hCocomm r).right i = r.left i :=
  rfl

end CoalgebraSweedlerHelpers

end Papers.arxiv_2305_04173
