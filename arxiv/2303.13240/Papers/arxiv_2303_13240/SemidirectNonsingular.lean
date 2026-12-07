module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail A. Mikheenko,
   Vitaly A. Roman'kov, "Equations over solvable groups", arXiv:2303.13240,
   https://arxiv.org/abs/2303.13240v3, DOI: https://doi.org/10.1016/j.jalgebra.2023.10.004.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.Nonsingular
public import PaperLib.GroupTheory.GroupExtension.KaloujnineKrasner
public import PaperLib.GroupTheory.Subgroup.Variety.Quasivariety
public import Papers.arxiv_2303_13240.PrimeLinearDependence

import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Nonsingular Systems over Split Extensions and Orbit Reduction

This module formalizes the augmentation-ideal module bridge, the key nonsingularity inheritance
criterion for $A$-orbits in $B * F(A \times X)$, and the split-extension solution construction
from Section 3 (`lines 785–908` and `823–866`) of Klyachko–Mikheenko–Roman'kov,
*Equations over solvable groups* (`arXiv:2303.13240`), under standard Lean axioms.

## Main declarations

- **Augmentation ideal and group-ring module bridge**:
  `Papers.arxiv_2303_13240.augmentationHom`,
  `Papers.arxiv_2303_13240.augmentationIdeal`,
  `Papers.arxiv_2303_13240.isPrime_augmentationIdeal`,
  `Papers.arxiv_2303_13240.augmentationQuotRingEquiv`,
  `Papers.arxiv_2303_13240.finsuppProdEquivFinsuppMonoidAlgebra`,
  `Papers.arxiv_2303_13240.finsuppProdEquivFinsuppMonoidAlgebra_mapDomain_mulLeft`,
  `Papers.arxiv_2303_13240.finsuppProdEquivFinsuppMonoidAlgebra_quotient`.
- **Key observation `(*)`**:
  `Papers.arxiv_2303_13240.semidirectNormalWord`,
  `Papers.arxiv_2303_13240.semidirectOrbitSystem`,
  `Papers.arxiv_2303_13240.isNonsingular_orbit_of_isNonsingular`.
- **Split-extension solution construction**:
  `Papers.arxiv_2303_13240.semidirectSystemGroup`,
  `Papers.arxiv_2303_13240.semidirectCharSubgroup`,
  `Papers.arxiv_2303_13240.semidirectCharSubgroup_characteristic`,
  `Papers.arxiv_2303_13240.semidirectBaseOvergroup`,
  `Papers.arxiv_2303_13240.semidirectBaseOvergroup_mem_of_isQuasivariety`,
  `Papers.arxiv_2303_13240.semidirectInducedAction`,
  `Papers.arxiv_2303_13240.exists_semidirect_solution_of_trivial_quotient`.
- **Concrete non-vacuity witness**:
  `Papers.arxiv_2303_13240.semidirectNonsingular_metabelian_witness`.

## Source correspondence

- `RAZR-U-E.TEX`, Section 3:
  - Augmentation ideal and free `ℤ[A]`-module identification (`lines 870–908`):
    `augmentationHom`, `augmentationIdeal`, `isPrime_augmentationIdeal`,
    `augmentationQuotRingEquiv`, `finsuppProdEquivFinsuppMonoidAlgebra`,
    `finsuppProdEquivFinsuppMonoidAlgebra_mapDomain_mulLeft`,
    `finsuppProdEquivFinsuppMonoidAlgebra_quotient`.
  - Key observation `(*)` (`lines 814–822`):
    `semidirectNormalWord`, `semidirectOrbitSystem`, `isNonsingular_orbit_of_isNonsingular`.
  - Split-extension construction `U`, `B_hat`, `G_tilde = B_hat ⋊ A` (`lines 825–866`):
    `semidirectSystemGroup`, `semidirectCharSubgroup`, `semidirectBaseOvergroup`,
    `semidirectInducedAction`, `exists_semidirect_solution_of_trivial_quotient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13240

open PaperLib PaperLib.Group Group TauCeti.GroupAlgGeom

universe u

section AugmentationBridge

/-- The augmentation ring homomorphism `ℤ[A] →+* ℤ` sending every group element `a : A` to `1`. -/
noncomputable def augmentationHom (A : Type*) [Group A] : MonoidAlgebra ℤ A →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ A (1 : A →* ℤ)).toRingHom

/-- Definitional unfolding of `augmentationHom`. -/
theorem augmentationHom_def (A : Type*) [Group A] :
    augmentationHom A = (MonoidAlgebra.lift ℤ ℤ A (1 : A →* ℤ)).toRingHom := by
  rfl

/-- Evaluation of `augmentationHom` on a single term `MonoidAlgebra.single a z`. -/
@[simp, grind =]
theorem augmentationHom_single (A : Type*) [Group A] (a : A) (z : ℤ) :
    augmentationHom A (MonoidAlgebra.single a z) = z := by
  simp [augmentationHom]

/-- The augmentation homomorphism `ℤ[A] →+* ℤ` is surjective. -/
theorem augmentationHom_surjective (A : Type*) [Group A] :
    Function.Surjective (augmentationHom A) :=
  fun z ↦ ⟨MonoidAlgebra.single 1 z, augmentationHom_single A 1 z⟩

/-- The augmentation ideal of `ℤ[A]`, defined as the kernel of `augmentationHom A`. -/
noncomputable def augmentationIdeal (A : Type*) [Group A] : Ideal (MonoidAlgebra ℤ A) :=
  RingHom.ker (augmentationHom A)

/-- Definitional unfolding of `augmentationIdeal`. -/
theorem augmentationIdeal_def (A : Type*) [Group A] :
    augmentationIdeal A = RingHom.ker (augmentationHom A) := by
  rfl

/-- Membership in `augmentationIdeal A` is equivalent to vanishing under `augmentationHom A`. -/
@[simp, grind =]
theorem mem_augmentationIdeal_iff (A : Type*) [Group A] (r : MonoidAlgebra ℤ A) :
    r ∈ augmentationIdeal A ↔ augmentationHom A r = 0 :=
  Iff.rfl

/-- Every difference `a - 1` lies in the augmentation ideal of `ℤ[A]`. -/
theorem single_sub_one_mem_augmentationIdeal (A : Type*) [Group A] (a : A) :
    MonoidAlgebra.single a (1 : ℤ) - 1 ∈ augmentationIdeal A := by
  rw [mem_augmentationIdeal_iff, map_sub, map_one, augmentationHom_single, sub_self]

/-- For a commutative group `A`, the augmentation ideal of `ℤ[A]` is prime (since
`ℤ[A] ⧸ augmentationIdeal A ≃+* ℤ` is an integral domain). -/
theorem isPrime_augmentationIdeal (A : Type*) [CommGroup A] :
    (augmentationIdeal A).IsPrime := by
  rw [augmentationIdeal_def]
  exact RingHom.ker_isPrime (augmentationHom A)

/-- The canonical ring isomorphism `ℤ[A] ⧸ augmentationIdeal A ≃+* ℤ` induced by the surjective
augmentation homomorphism. -/
noncomputable def augmentationQuotRingEquiv (A : Type*) [CommGroup A] :
    (MonoidAlgebra ℤ A ⧸ augmentationIdeal A) ≃+* ℤ :=
  RingHom.quotientKerEquivOfSurjective (augmentationHom_surjective A)

/-- Evaluation of `augmentationQuotRingEquiv` on a quotient class. -/
@[simp, grind =]
theorem augmentationQuotRingEquiv_mk (A : Type*) [CommGroup A] (r : MonoidAlgebra ℤ A) :
    augmentationQuotRingEquiv A (Ideal.Quotient.mk (augmentationIdeal A) r) =
      augmentationHom A r := by
  rw [augmentationQuotRingEquiv]
  rfl

/-- Evaluation of `(augmentationQuotRingEquiv A).symm` on an integer `z`. -/
theorem augmentationQuotRingEquiv_symm (A : Type*) [CommGroup A] (z : ℤ) :
    (augmentationQuotRingEquiv A).symm z =
      Ideal.Quotient.mk (augmentationIdeal A) (MonoidAlgebra.single 1 z) := by
  apply (augmentationQuotRingEquiv A).injective
  simp

private noncomputable def finsuppProdToMonoidAlgebra (A X : Type*) [Group A]
    (f : (A × X) →₀ ℤ) : X →₀ MonoidAlgebra ℤ A :=
  (Finsupp.curry (f.domCongr (Equiv.prodComm A X))).mapRange
    MonoidAlgebra.ofCoeff MonoidAlgebra.ofCoeff_zero

private noncomputable def monoidAlgebraToFinsuppProd (A X : Type*) [Group A]
    (g : X →₀ MonoidAlgebra ℤ A) : (A × X) →₀ ℤ :=
  (Finsupp.uncurry (g.mapRange MonoidAlgebra.coeff MonoidAlgebra.coeff_zero)).domCongr
    (Equiv.prodComm X A)

private lemma finsuppProdToMonoidAlgebra_apply_coeff (A X : Type*) [Group A]
    (f : (A × X) →₀ ℤ) (x : X) (a : A) :
    (finsuppProdToMonoidAlgebra A X f x).coeff a = f (a, x) := by
  simp [finsuppProdToMonoidAlgebra, Finsupp.curry_apply]

private lemma monoidAlgebraToFinsuppProd_apply (A X : Type*) [Group A]
    (g : X →₀ MonoidAlgebra ℤ A) (p : A × X) :
    monoidAlgebraToFinsuppProd A X g p = (g p.2).coeff p.1 := by
  simp [monoidAlgebraToFinsuppProd, Finsupp.uncurry_apply]

/-- The canonical `ℤ`-linear equivalence `((A × X) →₀ ℤ) ≃ₗ[ℤ] (X →₀ ℤ[A])` identifying the free
abelian group on `A × X` with the free `ℤ[A]`-module on `X` via `(a, x) ↦ single x (single a 1)`. -/
noncomputable def finsuppProdEquivFinsuppMonoidAlgebra (A X : Type*) [Group A] :
    ((A × X) →₀ ℤ) ≃ₗ[ℤ] (X →₀ MonoidAlgebra ℤ A) where
  toFun := finsuppProdToMonoidAlgebra A X
  invFun := monoidAlgebraToFinsuppProd A X
  map_add' f₁ f₂ := by
    ext x a
    simp [finsuppProdToMonoidAlgebra_apply_coeff]
  map_smul' z f := by
    ext x a
    simp only [finsuppProdToMonoidAlgebra_apply_coeff, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [MonoidAlgebra.coeff_smul]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, finsuppProdToMonoidAlgebra_apply_coeff]
  left_inv f := by
    ext ⟨a, x⟩
    rw [monoidAlgebraToFinsuppProd_apply, finsuppProdToMonoidAlgebra_apply_coeff]
  right_inv g := by
    ext x a
    change (finsuppProdToMonoidAlgebra A X (monoidAlgebraToFinsuppProd A X g) x).coeff a =
      (g x).coeff a
    rw [finsuppProdToMonoidAlgebra_apply_coeff, monoidAlgebraToFinsuppProd_apply]

/-- Coefficient evaluation of `finsuppProdEquivFinsuppMonoidAlgebra`. -/
@[simp, grind =]
theorem finsuppProdEquivFinsuppMonoidAlgebra_apply_coeff (A X : Type*) [Group A]
    (f : (A × X) →₀ ℤ) (x : X) (a : A) :
    (finsuppProdEquivFinsuppMonoidAlgebra A X f x).coeff a = f (a, x) :=
  finsuppProdToMonoidAlgebra_apply_coeff A X f x a

/-- Evaluation of `(finsuppProdEquivFinsuppMonoidAlgebra A X).symm`. -/
@[simp, grind =]
theorem finsuppProdEquivFinsuppMonoidAlgebra_symm_apply (A X : Type*) [Group A]
    (g : X →₀ MonoidAlgebra ℤ A) (p : A × X) :
    (finsuppProdEquivFinsuppMonoidAlgebra A X).symm g p = (g p.2).coeff p.1 :=
  monoidAlgebraToFinsuppProd_apply A X g p

/-- `finsuppProdEquivFinsuppMonoidAlgebra` sends `Finsupp.single (a, x) z` to
`Finsupp.single x (MonoidAlgebra.single a z)`. -/
@[simp, grind =]
theorem finsuppProdEquivFinsuppMonoidAlgebra_single (A X : Type*) [Group A]
    (a : A) (x : X) (z : ℤ) :
    finsuppProdEquivFinsuppMonoidAlgebra A X (Finsupp.single (a, x) z) =
      Finsupp.single x (MonoidAlgebra.single a z) := by
  classical
  ext x' a'
  simp only [finsuppProdEquivFinsuppMonoidAlgebra_apply_coeff, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases ha : a = a' <;> simp [hx, ha]

/-- `finsuppProdEquivFinsuppMonoidAlgebra` intertwines left `A`-translation on `(A × X) →₀ ℤ`
with scalar multiplication by `MonoidAlgebra.single a 1` on `X →₀ ℤ[A]`. -/
theorem finsuppProdEquivFinsuppMonoidAlgebra_mapDomain_mulLeft (A X : Type*) [Group A]
    (a : A) (f : (A × X) →₀ ℤ) :
    finsuppProdEquivFinsuppMonoidAlgebra A X (Finsupp.mapDomain (Prod.map (a * ·) id) f) =
      MonoidAlgebra.single a (1 : ℤ) • finsuppProdEquivFinsuppMonoidAlgebra A X f := by
  classical
  ext x a'
  have hinj : Function.Injective (Prod.map (a * ·) (id : X → X)) :=
    (mul_right_injective a).prodMap Function.injective_id
  have hpre :
      Finsupp.mapDomain (Prod.map (a * ·) id) f (a', x) = f (a⁻¹ * a', x) := by
    have heq : (a', x) = Prod.map (a * ·) id (a⁻¹ * a', x) := by
      simp
    rw [heq, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single (a⁻¹ * a', x)]
    · simp
    · intro p _ hp
      rw [Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) hp
    · intro _
      simp
  simp only [finsuppProdEquivFinsuppMonoidAlgebra_apply_coeff, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  exact hpre

/-- `finsuppProdEquivFinsuppMonoidAlgebra` intertwines `Finsupp.mapDomain Prod.snd` with reduction
modulo the augmentation ideal `augmentationIdeal A • ⊤`. -/
theorem finsuppProdEquivFinsuppMonoidAlgebra_quotient (A X : Type*) [CommGroup A]
    (f : (A × X) →₀ ℤ) :
    (finsuppQuotSMulTopEquiv (augmentationIdeal A) X
      (Submodule.Quotient.mk (finsuppProdEquivFinsuppMonoidAlgebra A X f))).mapRange
        (augmentationQuotRingEquiv A) (map_zero _) =
      Finsupp.mapDomain Prod.snd f := by
  let lhs : ((A × X) →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) :=
    { toFun g :=
        (finsuppQuotSMulTopEquiv (augmentationIdeal A) X
          (Submodule.Quotient.mk (finsuppProdEquivFinsuppMonoidAlgebra A X g))).mapRange
            (augmentationQuotRingEquiv A) (map_zero _)
      map_add' g₁ g₂ := by
        ext x
        simp [map_add]
      map_smul' z g := by
        ext x
        simp [map_smul] }
  let rhs : ((A × X) →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) :=
    (Finsupp.mapDomain.addMonoidHom (α := A × X) (β := X) (M := ℤ) Prod.snd).toIntLinearMap
  have heq : lhs = rhs := by
    apply Finsupp.lhom_ext'
    rintro ⟨a, x⟩
    apply LinearMap.ext_ring
    simp [lhs, rhs, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun heq f

end AugmentationBridge

section KeyObservation

private lemma exponentSum_coprodFreeGroupAction {B A X : Type*} [Group B] [Group A]
    (φ : A →* MulAut B) (a : A) (u : GX B (A × X)) :
    exponentSum (SemidirectProduct.coprodFreeGroupAction φ X a u) =
      Finsupp.mapDomain (Prod.map (a * ·) id) (exponentSum u) := by
  let lhs : GX B (A × X) →* Multiplicative ((A × X) →₀ ℤ) :=
    exponentSumHom.comp (SemidirectProduct.coprodFreeGroupAction φ X a).toMonoidHom
  let rhs : GX B (A × X) →* Multiplicative ((A × X) →₀ ℤ) :=
    (Finsupp.mapDomain.addMonoidHom (Prod.map (a * ·) id)).toMultiplicative.comp exponentSumHom
  have hhom : lhs = rhs := by
    apply Monoid.Coprod.hom_ext
    · ext b
      simp [lhs, rhs]
    · apply FreeGroup.ext_hom
      rintro ⟨a', x⟩
      simp [lhs, rhs, Finsupp.mapDomain_single]
  rw [exponentSum_def, exponentSum_def]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom u)

private lemma exponentSum_symm_inl {B A X : Type*} [Group B] [Group A]
    (φ : A →* MulAut B) (u : GX B (A × X)) :
    exponentSum ((SemidirectProduct.coprodFreeGroupMulEquiv φ X).symm (SemidirectProduct.inl u)) =
      Finsupp.mapDomain Prod.snd (exponentSum u) := by
  let lhs : GX B (A × X) →* Multiplicative (X →₀ ℤ) :=
    exponentSumHom.comp
      ((SemidirectProduct.coprodFreeGroupMulEquiv φ X).symm.toMonoidHom.comp SemidirectProduct.inl)
  let rhs : GX B (A × X) →* Multiplicative (X →₀ ℤ) :=
    (Finsupp.mapDomain.addMonoidHom Prod.snd).toMultiplicative.comp exponentSumHom
  have hhom : lhs = rhs := by
    apply Monoid.Coprod.hom_ext
    · ext b
      simp [lhs, rhs]
    · apply FreeGroup.ext_hom
      rintro ⟨a, x⟩
      simp [lhs, rhs, Finsupp.mapDomain_single]
  rw [exponentSum_def, exponentSum_def]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom u)

private lemma linearIndependent_smul_single_of_linearIndependent_monoidAlgebra
    {A M I : Type*} [CommGroup A] [AddCommGroup M] [Module (MonoidAlgebra ℤ A) M]
    (m : I → M) (hli : LinearIndependent (MonoidAlgebra ℤ A) m) :
    LinearIndependent ℤ (fun p : I × A ↦ MonoidAlgebra.single p.2 (1 : ℤ) • m p.1) := by
  classical
  rw [linearIndependent_iff] at hli ⊢
  intro c hc
  let r : I →₀ MonoidAlgebra ℤ A :=
    (Finsupp.curry c).mapRange MonoidAlgebra.ofCoeff MonoidAlgebra.ofCoeff_zero
  have hr_coeff (i : I) (a : A) : (r i).coeff a = c (i, a) := by
    simp [r, Finsupp.curry_apply]
  have hr_sum : Finsupp.linearCombination (MonoidAlgebra ℤ A) m r = 0 := by
    rw [Finsupp.linearCombination_apply, ← hc, Finsupp.linearCombination_apply]
    have h1 :
        (c.sum fun p z ↦ z • (MonoidAlgebra.single p.2 (1 : ℤ) • m p.1)) =
          (Finsupp.curry c).sum fun i fi ↦
            fi.sum fun a z ↦ z • (MonoidAlgebra.single a (1 : ℤ) • m i) :=
      (Finsupp.sum_curry_index c (fun i a z ↦ z • (MonoidAlgebra.single a (1 : ℤ) • m i))).symm
    rw [h1]
    simp only [r]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    have hri :
        (Finsupp.curry c i).sum (fun a z ↦ z • (MonoidAlgebra.single a (1 : ℤ) • m i)) =
          MonoidAlgebra.ofCoeff (Finsupp.curry c i) • m i := by
      have hdecomp :
          (Finsupp.curry c i).sum (fun a z ↦ MonoidAlgebra.single a z) =
            MonoidAlgebra.ofCoeff (Finsupp.curry c i) :=
        MonoidAlgebra.sum_coeff_single (MonoidAlgebra.ofCoeff (Finsupp.curry c i))
      conv_rhs =>
        rw [← hdecomp, Finsupp.sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      rw [← Int.cast_smul_eq_zsmul (MonoidAlgebra ℤ A), smul_smul]
      congr 1
      ext a'
      simp [MonoidAlgebra.intCast_def]
    exact hri.symm
  have hr0 : r = 0 := hli r hr_sum
  ext ⟨i, a⟩
  have hia := DFunLike.congr_fun hr0 i
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ A ↦ x.coeff a) hia
  simpa [hr_coeff] using hcoeff

/-- The normal-factor projection in `B[A × X]` of a word in `(B ⋊[φ] A)[X]` under the canonical
semidirect free-product isomorphism `(B ⋊[φ] A)[X] ≃* B[A × X] ⋊ A`. -/
def semidirectNormalWord {B A X : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : GX (B ⋊[φ] A) X) : GX B (A × X) :=
  (SemidirectProduct.coprodFreeGroupMulEquiv φ X w).left

/-- Definitional unfolding of `semidirectNormalWord`. -/
theorem semidirectNormalWord_def {B A X : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : GX (B ⋊[φ] A) X) :
    semidirectNormalWord φ w = (SemidirectProduct.coprodFreeGroupMulEquiv φ X w).left := by
  rfl

/-- The `A`-orbit system `{v_i · a | i ∈ I, a ∈ A}` in `B[A × X]` associated to an indexed system
`w : I → (B ⋊[φ] A)[X]`. -/
def semidirectOrbitSystem {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (p : I × A) : GX B (A × X) :=
  SemidirectProduct.coprodFreeGroupAction φ X p.2 (semidirectNormalWord φ (w p.1))

/-- Definitional unfolding of `semidirectOrbitSystem`. -/
theorem semidirectOrbitSystem_def {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (p : I × A) :
    semidirectOrbitSystem φ w p =
      SemidirectProduct.coprodFreeGroupAction φ X p.2 (semidirectNormalWord φ (w p.1)) := by
  rfl

/-- **Key observation (`*`)**: if `w : I → (B ⋊[φ] A)[X]` is a nonsingular system over a split
extension with torsion-free abelian quotient `A` whose induced system in `A` is solved by the
identity tuple, then the full `A`-orbit system `semidirectOrbitSystem φ w` in `B[A × X]` is
nonsingular. -/
theorem isNonsingular_orbit_of_isNonsingular {B A X I : Type*} [Group B] [CommGroup A]
    [IsMulTorsionFree A] (φ : A →* MulAut B) {w : I → GX (B ⋊[φ] A) X}
    (hw : IsNonsingular w)
    (hw_triv : ∀ i, Monoid.Coprod.lift SemidirectProduct.rightHom 1 (w i) = 1) :
    IsNonsingular (semidirectOrbitSystem φ w) := by
  rw [isNonsingular_iff_linearIndependent_int]
  by_contra hdepZ
  let e : ((A × X) →₀ ℤ) ≃ₗ[ℤ] (X →₀ MonoidAlgebra ℤ A) :=
    finsuppProdEquivFinsuppMonoidAlgebra A X
  let m : I → (X →₀ MonoidAlgebra ℤ A) :=
    fun i ↦ e (exponentSum (semidirectNormalWord φ (w i)))
  have horbit_eq (p : I × A) :
      e (exponentSum (semidirectOrbitSystem φ w p)) =
        MonoidAlgebra.single p.2 (1 : ℤ) • m p.1 := by
    rw [semidirectOrbitSystem_def, exponentSum_coprodFreeGroupAction]
    exact finsuppProdEquivFinsuppMonoidAlgebra_mapDomain_mulLeft A X p.2
      (exponentSum (semidirectNormalWord φ (w p.1)))
  have hdep_smul :
      ¬ LinearIndependent ℤ (fun p : I × A ↦ MonoidAlgebra.single p.2 (1 : ℤ) • m p.1) := by
    intro hli
    apply hdepZ
    have hcomp :
        LinearIndependent ℤ
          (e.toLinearMap ∘ fun p : I × A ↦ exponentSum (semidirectOrbitSystem φ w p)) := by
      have heq :
          (e.toLinearMap ∘ fun p : I × A ↦ exponentSum (semidirectOrbitSystem φ w p)) =
            (fun p : I × A ↦ MonoidAlgebra.single p.2 (1 : ℤ) • m p.1) :=
        funext horbit_eq
      rwa [heq]
    exact hcomp.of_comp
  have hdepR : ¬ LinearIndependent (MonoidAlgebra ℤ A) m :=
    fun hli ↦ hdep_smul (linearIndependent_smul_single_of_linearIndependent_monoidAlgebra m hli)
  have hdom : IsDomain (MonoidAlgebra ℤ A) := MonoidAlgebra.isDomain_of_isMulTorsionFree ℤ A
  have hprime : (augmentationIdeal A).IsPrime := isPrime_augmentationIdeal A
  have hdepQ :
      ¬ LinearIndependent (MonoidAlgebra ℤ A ⧸ augmentationIdeal A)
        (fun i ↦
          (Submodule.Quotient.mk (m i) :
            (X →₀ MonoidAlgebra ℤ A) ⧸
              (augmentationIdeal A •
                (⊤ : Submodule (MonoidAlgebra ℤ A) (X →₀ MonoidAlgebra ℤ A))))) :=
    not_linearIndependent_quotient_of_not_linearIndependent (augmentationIdeal A) m hdepR
  apply hdepQ
  rw [linearIndependent_iff]
  intro cQ hlinQ
  let c : I →₀ ℤ := cQ.mapRange (augmentationQuotRingEquiv A) (map_zero _)
  let mapQuotToInt :
      ((X →₀ MonoidAlgebra ℤ A) ⧸
        (augmentationIdeal A • (⊤ : Submodule (MonoidAlgebra ℤ A) (X →₀ MonoidAlgebra ℤ A)))) →+
      (X →₀ ℤ) :=
    (Finsupp.mapRange.addMonoidHom (augmentationQuotRingEquiv A).toAddMonoidHom).comp
      (finsuppQuotSMulTopEquiv (augmentationIdeal A) X).toAddMonoidHom
  have hc_sum : Finsupp.linearCombination ℤ (fun i ↦ exponentSum (w i)) c = 0 := by
    have hmap : mapQuotToInt
        (Finsupp.linearCombination (MonoidAlgebra ℤ A ⧸ augmentationIdeal A)
          (fun i ↦
            (Submodule.Quotient.mk (m i) :
              (X →₀ MonoidAlgebra ℤ A) ⧸
                (augmentationIdeal A •
                  (⊤ : Submodule (MonoidAlgebra ℤ A) (X →₀ MonoidAlgebra ℤ A)))))
          cQ) = 0 := by
      rw [hlinQ, map_zero]
    rw [Finsupp.linearCombination_apply] at hmap ⊢
    rw [← hmap, map_finsuppSum]
    simp only [c]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    have hsmul_q :
        mapQuotToInt (cQ i • Submodule.Quotient.mk (m i)) =
          augmentationQuotRingEquiv A (cQ i) • mapQuotToInt (Submodule.Quotient.mk (m i)) := by
      ext x
      simp [mapQuotToInt, map_mul]
    rw [hsmul_q]
    congr 1
    symm
    change
      (finsuppQuotSMulTopEquiv (augmentationIdeal A) X
        (Submodule.Quotient.mk
          (finsuppProdEquivFinsuppMonoidAlgebra A X
            (exponentSum (semidirectNormalWord φ (w i)))))).mapRange
          (augmentationQuotRingEquiv A) (map_zero _) =
        exponentSum (w i)
    rw [finsuppProdEquivFinsuppMonoidAlgebra_quotient A X
      (exponentSum (semidirectNormalWord φ (w i)))]
    have hwi := SemidirectProduct.eq_symm_inl_of_lift_rightHom_eq_one φ X (hw_triv i)
    rw [← semidirectNormalWord_def] at hwi
    have hsymm := exponentSum_symm_inl φ (semidirectNormalWord φ (w i))
    rw [← hwi] at hsymm
    exact hsymm.symm
  have hc0 : c = 0 :=
    linearIndependent_iff.mp (isNonsingular_iff_linearIndependent_int.mp hw) c hc_sum
  ext i
  have hi := DFunLike.congr_fun hc0 i
  simp only [c, Finsupp.mapRange_apply, Finsupp.zero_apply, AddEquivClass.map_eq_zero_iff] at hi
  exact hi

end KeyObservation

section SplitExtensionConstruction

/-- The universal system group `U = B[A × X] ⧸ ncl({v_i · a | i ∈ I, a ∈ A})` associated to the
`A`-orbit system of `w : I → (B ⋊[φ] A)[X]`. -/
abbrev semidirectSystemGroup {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) : Type _ :=
  SystemGroup B (Set.range (semidirectOrbitSystem φ w))

/-- The characteristic kernel `N_char = ⨅ (ψ : U →* B_tilde), ψ.ker` of all homomorphisms from
`semidirectSystemGroup φ w` into a target group `B_tilde`. -/
def semidirectCharSubgroup {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] :
    Subgroup (semidirectSystemGroup φ w) :=
  ⨅ (ψ : semidirectSystemGroup φ w →* B_tilde), ψ.ker

/-- Definitional unfolding of `semidirectCharSubgroup`. -/
theorem semidirectCharSubgroup_def {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] :
    semidirectCharSubgroup φ w B_tilde =
      ⨅ (ψ : semidirectSystemGroup φ w →* B_tilde), ψ.ker := by
  rfl

/-- `semidirectCharSubgroup φ w B_tilde` is a characteristic subgroup of
`semidirectSystemGroup φ w`. -/
theorem semidirectCharSubgroup_characteristic {B A X I : Type*} [Group B] [Group A]
    (φ : A →* MulAut B) (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] :
    (semidirectCharSubgroup φ w B_tilde).Characteristic := by
  refine Subgroup.characteristic_iff_le_comap.mpr fun ϕ u hu ↦ ?_
  rw [semidirectCharSubgroup_def, Subgroup.mem_iInf] at hu
  rw [Subgroup.mem_comap, semidirectCharSubgroup_def, Subgroup.mem_iInf]
  intro ψ
  rw [MonoidHom.mem_ker]
  exact hu (ψ.comp ϕ.toMonoidHom)

scoped instance instNormalSemidirectCharSubgroup {B A X I : Type*} [Group B] [Group A]
    (φ : A →* MulAut B) (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] :
    (semidirectCharSubgroup φ w B_tilde).Normal where
  conj_mem n hn g := by
    rw [semidirectCharSubgroup_def, Subgroup.mem_iInf] at hn ⊢
    intro ψ
    exact ψ.normal_ker.conj_mem n (hn ψ) g

/-- The quotient `B_hat = U ⧸ N_char` used as the base group of the split overgroup
`B_hat ⋊ A`. -/
abbrev semidirectBaseOvergroup {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] : Type _ :=
  semidirectSystemGroup φ w ⧸ semidirectCharSubgroup φ w B_tilde

/-- The canonical coefficient homomorphism `B →* B_hat`. -/
def semidirectBaseOvergroupCoeff {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] :
    B →* semidirectBaseOvergroup φ w B_tilde :=
  (QuotientGroup.mk' (semidirectCharSubgroup φ w B_tilde)).comp
    (SystemGroup.coeff (Set.range (semidirectOrbitSystem φ w)))

/-- When `B_tilde` carries a solution of `semidirectOrbitSystem φ w` over an injective
coefficient map `ι_tilde : B →* B_tilde`, the canonical map `B →* B_hat` is injective. -/
theorem semidirectBaseOvergroupCoeff_injective {B A X I B_tilde : Type*} [Group B] [Group A]
    [Group B_tilde] (φ : A →* MulAut B) (w : I → GX (B ⋊[φ] A) X)
    {ι_tilde : B →* B_tilde} (hι_tilde : Function.Injective ι_tilde)
    {sol_tilde : A × X → B_tilde}
    (hsol : ∀ p : I × A, eval ι_tilde sol_tilde (semidirectOrbitSystem φ w p) = 1) :
    Function.Injective (semidirectBaseOvergroupCoeff φ w B_tilde) := by
  let ψ₀ : semidirectSystemGroup φ w →* B_tilde :=
    (SystemGroup.evalGHom (ι := ι_tilde) (S := Set.range (semidirectOrbitSystem φ w))
      (v := sol_tilde) (mem_V.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ hsol p)).toMonoidHom
  refine (injective_iff_map_eq_one (semidirectBaseOvergroupCoeff φ w B_tilde)).mpr fun b hb ↦ ?_
  rw [semidirectBaseOvergroupCoeff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, semidirectCharSubgroup_def, Subgroup.mem_iInf] at hb
  have hb0 : ψ₀ (SystemGroup.coeff (Set.range (semidirectOrbitSystem φ w)) b) = 1 := hb ψ₀
  have hcoeff : ψ₀ (SystemGroup.coeff (Set.range (semidirectOrbitSystem φ w)) b) = ι_tilde b :=
    (SystemGroup.evalGHom (ι := ι_tilde) (S := Set.range (semidirectOrbitSystem φ w))
      (v := sol_tilde) (mem_V.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ hsol p)).map_coeff b
  exact hι_tilde (hcoeff.symm.trans (hb0.trans (map_one ι_tilde).symm))

/-- If `K` is a quasivariety in universe `u` and `K B_tilde`, then `K B_hat` holds because
`B_hat` embeds into the Cartesian power `(U →* B_tilde) → B_tilde`. -/
theorem semidirectBaseOvergroup_mem_of_isQuasivariety
    {K : ∀ (H : Type u) [Group H], Prop} (hK : IsQuasivariety K)
    {B A X I B_tilde : Type u} [Group B] [Group A] [Group B_tilde]
    (φ : A →* MulAut B) (w : I → GX (B ⋊[φ] A) X) (hKB_tilde : K B_tilde) :
    K (semidirectBaseOvergroup φ w B_tilde) := by
  let U := semidirectSystemGroup φ w
  let Φ := U →* B_tilde
  let ev : U →* (Φ → B_tilde) :=
    { toFun u ψ := ψ u
      map_one' := funext fun ψ ↦ map_one ψ
      map_mul' u₁ u₂ := funext fun ψ ↦ map_mul ψ u₁ u₂ }
  have hker : ev.ker = semidirectCharSubgroup φ w B_tilde := by
    ext u
    simp only [ev, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, funext_iff, Pi.one_apply,
      semidirectCharSubgroup_def, Subgroup.mem_iInf]
    exact Iff.rfl
  let emb : semidirectBaseOvergroup φ w B_tilde →* (Φ → B_tilde) :=
    (QuotientGroup.kerLift ev).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom
  have hemb_inj : Function.Injective emb :=
    (QuotientGroup.kerLift_injective ev).comp (MulEquiv.injective _)
  exact hK.of_injective (hK.pi (fun _ : Φ ↦ hKB_tilde)) emb hemb_inj

private lemma map_normalClosure_orbit_eq {B A X I : Type*} [Group B] [Group A]
    (φ : A →* MulAut B) (w : I → GX (B ⋊[φ] A) X) (a : A) :
    Subgroup.map (SemidirectProduct.coprodFreeGroupAction φ X a).toMonoidHom
      (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w))) =
      Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)) := by
  let S := Set.range (semidirectOrbitSystem φ w)
  have hle : ∀ g : A,
      Subgroup.normalClosure S ≤
        (Subgroup.normalClosure S).comap
          (SemidirectProduct.coprodFreeGroupAction φ X g).toMonoidHom := by
    intro g
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨⟨i, a'⟩, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    have hact :
        SemidirectProduct.coprodFreeGroupAction φ X g (semidirectOrbitSystem φ w (i, a')) =
          semidirectOrbitSystem φ w (i, g * a') := by
      simp [semidirectOrbitSystem, map_mul]
    rw [hact]
    exact Subgroup.subset_normalClosure ⟨(i, g * a'), rfl⟩
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    exact hle a
  · intro u hu
    refine ⟨SemidirectProduct.coprodFreeGroupAction φ X a⁻¹ u, hle a⁻¹ hu, ?_⟩
    simp

private noncomputable def quotientMulAutOfCharacteristic {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hN : N.Characteristic) (ϕ : MulAut G) : MulAut (G ⧸ N) where
  toFun := QuotientGroup.map N N ϕ.toMonoidHom (Subgroup.characteristic_iff_le_comap.mp hN ϕ)
  invFun :=
    QuotientGroup.map N N ϕ.symm.toMonoidHom (Subgroup.characteristic_iff_le_comap.mp hN ϕ.symm)
  left_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp [QuotientGroup.map_mk]
  right_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp [QuotientGroup.map_mk]
  map_mul' := map_mul _

/-- The induced automorphism action of `A` on `semidirectSystemGroup φ w`. -/
noncomputable def semidirectSystemAction {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) : A →* MulAut (semidirectSystemGroup φ w) where
  toFun a :=
    { toFun :=
        QuotientGroup.map
          (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)))
          (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)))
          (SemidirectProduct.coprodFreeGroupAction φ X a).toMonoidHom
          (by
            rw [← Subgroup.map_le_iff_le_comap]
            exact (map_normalClosure_orbit_eq φ w a).le)
      invFun :=
        QuotientGroup.map
          (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)))
          (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)))
          (SemidirectProduct.coprodFreeGroupAction φ X a⁻¹).toMonoidHom
          (by
            rw [← Subgroup.map_le_iff_le_comap]
            exact (map_normalClosure_orbit_eq φ w a⁻¹).le)
      left_inv q := by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        simp [QuotientGroup.map_mk]
      right_inv q := by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        simp [QuotientGroup.map_mk]
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    simp [QuotientGroup.map_mk]
  map_mul' a₁ a₂ := by
    apply MulEquiv.ext
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    simp [QuotientGroup.map_mk, map_mul]

/-- The induced automorphism action `φ_hat : A →* MulAut B_hat` on `B_hat = U ⧸ N_char`,
well-defined because `N_char` is characteristic in `U`. -/
noncomputable def semidirectInducedAction {B A X I : Type*} [Group B] [Group A] (φ : A →* MulAut B)
    (w : I → GX (B ⋊[φ] A) X) (B_tilde : Type*) [Group B_tilde] :
    A →* MulAut (semidirectBaseOvergroup φ w B_tilde) where
  toFun a :=
    quotientMulAutOfCharacteristic
      (semidirectCharSubgroup φ w B_tilde)
      (semidirectCharSubgroup_characteristic φ w B_tilde)
      (semidirectSystemAction φ w a)
  map_one' := by
    apply MulEquiv.ext
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    simp [quotientMulAutOfCharacteristic, QuotientGroup.map_mk]
  map_mul' a₁ a₂ := by
    apply MulEquiv.ext
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    simp [quotientMulAutOfCharacteristic, QuotientGroup.map_mk, map_mul]

/-- The canonical coefficient map `B →* B_hat` is `A`-equivariant with respect to `φ` and
`semidirectInducedAction`. -/
theorem semidirectInducedAction_coeff {B A X I B_tilde : Type*} [Group B] [Group A]
    [Group B_tilde] (φ : A →* MulAut B) (w : I → GX (B ⋊[φ] A) X) (a : A) (b : B) :
    semidirectInducedAction φ w B_tilde a (semidirectBaseOvergroupCoeff φ w B_tilde b) =
      semidirectBaseOvergroupCoeff φ w B_tilde (φ a b) := by
  simp [semidirectInducedAction, quotientMulAutOfCharacteristic, semidirectSystemAction,
    semidirectBaseOvergroupCoeff, QuotientGroup.map_mk]

private lemma classExtension_semidirectProduct
    {K : ∀ (H : Type u) [Group H], Prop} (hKqvar : IsQuasivariety K)
    {B_hat A : Type u} [Group B_hat] [CommGroup A] [IsMulTorsionFree A]
    (hKB_hat : K B_hat) (φ_hat : A →* MulAut B_hat) :
    ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H) (B_hat ⋊[φ_hat] A) := by
  rw [classExtension_iff]
  let N : Subgroup (B_hat ⋊[φ_hat] A) :=
    (SemidirectProduct.rightHom : (B_hat ⋊[φ_hat] A) →* A).ker
  have hN_norm : N.Normal := MonoidHom.normal_ker _
  have hrange : (SemidirectProduct.inl : B_hat →* (B_hat ⋊[φ_hat] A)).range = N :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  let eN : B_hat ≃* N :=
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans (MulEquiv.subgroupCongr hrange)
  let eQ : ((B_hat ⋊[φ_hat] A) ⧸ N) ≃* A :=
    QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
      SemidirectProduct.rightHom_surjective
  have : HasUniqueRoots A := IsMulTorsionFree.hasUniqueRoots
  have hcommQ : IsMulCommutative ((B_hat ⋊[φ_hat] A) ⧸ N) :=
    ⟨⟨fun q₁ q₂ ↦ eQ.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have htfQ : IsMulTorsionFree ((B_hat ⋊[φ_hat] A) ⧸ N) :=
    ⟨fun n hn q₁ q₂ _ hpow ↦
      eQ.injective
        (pow_left_injective hn
          (show eQ q₁ ^ n = eQ q₂ ^ n by rw [← map_pow, ← map_pow, hpow]))⟩
  exact ⟨N, hN_norm, isIsoClosed_iff.mp hKqvar.isIsoClosed eN hKB_hat, ⟨hcommQ, htfQ⟩⟩

/-- **Split-extension solution construction**: if `K` is a Howie quasivariety, `B ∈ K`, `A` is
torsion-free abelian, and `w : I → (B ⋊[φ] A)[X]` is a nonsingular system whose induced system
in `A` is solved by the identity tuple, then `w` is solvable in an overgroup `B_hat ⋊ A` lying in
`ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H)`. -/
theorem exists_semidirect_solution_of_trivial_quotient
    {K : ∀ (H : Type u) [Group H], Prop} (hK : IsHowieQuasivariety K)
    {B A X I : Type u} [Group B] (hKB : K B) [CommGroup A] [IsMulTorsionFree A]
    (φ : A →* MulAut B) {w : I → GX (B ⋊[φ] A) X} (hw : IsNonsingular w)
    (hw_triv : ∀ i, Monoid.Coprod.lift SemidirectProduct.rightHom 1 (w i) = 1) :
    IsSolvableInClass
      (ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H)) w := by
  obtain ⟨hKqvar, hKhowie⟩ := isHowieQuasivariety_iff.mp hK
  have hvOrbit : IsNonsingular (semidirectOrbitSystem φ w) :=
    isNonsingular_orbit_of_isNonsingular φ hw hw_triv
  obtain ⟨B_tilde, instB_tilde, ι_tilde, sol_tilde, hKB_tilde, hι_tilde, hsol_tilde⟩ :=
    isSolvableInClass_iff.mp
      (isHowieClass_iff.mp hKhowie B hKB (A × X) (I × A) (semidirectOrbitSystem φ w) hvOrbit)
  let B_hat := semidirectBaseOvergroup φ w B_tilde
  let φ_hat := semidirectInducedAction φ w B_tilde
  let G_tilde := B_hat ⋊[φ_hat] A
  have hKB_hat : K B_hat :=
    semidirectBaseOvergroup_mem_of_isQuasivariety hKqvar φ w hKB_tilde
  let ι_B : B →* B_hat := semidirectBaseOvergroupCoeff φ w B_tilde
  have hι_B_inj : Function.Injective ι_B :=
    semidirectBaseOvergroupCoeff_injective φ w hι_tilde hsol_tilde
  let ι : (B ⋊[φ] A) →* G_tilde :=
    { toFun p := ⟨ι_B p.left, p.right⟩
      map_one' := by
        ext <;> simp
      map_mul' p₁ p₂ := by
        ext
        · dsimp only
          rw [SemidirectProduct.mul_left, map_mul, SemidirectProduct.mul_left,
            semidirectInducedAction_coeff]
        · rfl }
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ h
    ext
    · exact hι_B_inj (congrArg (SemidirectProduct.left : G_tilde → B_hat) h)
    · exact congrArg (SemidirectProduct.right : G_tilde → A) h
  let sol : X → G_tilde := fun x ↦
    SemidirectProduct.inl
      ((QuotientGroup.mk' (semidirectCharSubgroup φ w B_tilde))
        (QuotientGroup.mk' (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)))
          (Monoid.Coprod.inr (FreeGroup.of ((1 : A), x)))))
  have hclass : ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H) G_tilde :=
    classExtension_semidirectProduct hKqvar hKB_hat φ_hat
  rw [isSolvableInClass_iff]
  refine ⟨G_tilde, inferInstance, ι, sol, hclass, hι_inj, fun i ↦ ?_⟩
  let Φ₁ : GX B (A × X) →* G_tilde :=
    (eval ι sol).comp
      ((SemidirectProduct.coprodFreeGroupMulEquiv φ X).symm.toMonoidHom.comp SemidirectProduct.inl)
  let Φ₂ : GX B (A × X) →* G_tilde :=
    SemidirectProduct.inl.comp
      ((QuotientGroup.mk' (semidirectCharSubgroup φ w B_tilde)).comp
        (QuotientGroup.mk' (Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)))))
  have hΦ : Φ₁ = Φ₂ := by
    apply Monoid.Coprod.hom_ext
    · ext b
      · dsimp only [Φ₁, Φ₂, ι, ι_B]
        simp [semidirectBaseOvergroupCoeff]
      · dsimp only [Φ₁, Φ₂, ι]
        simp
    · apply FreeGroup.ext_hom
      rintro ⟨a, x⟩
      have h1 :
          Φ₁ (Monoid.Coprod.inr (FreeGroup.of (a, x))) =
            SemidirectProduct.inr a * sol x * (SemidirectProduct.inr a)⁻¹ := by
        dsimp only [Φ₁, ι]
        simp [map_mul, map_inv]
      have h2 :
          SemidirectProduct.inr a * sol x * (SemidirectProduct.inr a)⁻¹ =
            Φ₂ (Monoid.Coprod.inr (FreeGroup.of (a, x))) := by
        dsimp only [sol, Φ₂, MonoidHom.comp_apply]
        rw [← map_inv, ← SemidirectProduct.inl_aut (φ := φ_hat)]
        congr 1
        dsimp only [φ_hat]
        simp [semidirectInducedAction, quotientMulAutOfCharacteristic, semidirectSystemAction]
      exact h1.trans h2
  have hwi :
      w i = (SemidirectProduct.coprodFreeGroupMulEquiv φ X).symm
        (SemidirectProduct.inl (semidirectNormalWord φ (w i))) :=
    SemidirectProduct.eq_symm_inl_of_lift_rightHom_eq_one φ X (hw_triv i)
  have hmem :
      semidirectNormalWord φ (w i) ∈
        Subgroup.normalClosure (Set.range (semidirectOrbitSystem φ w)) := by
    have heq : semidirectNormalWord φ (w i) = semidirectOrbitSystem φ w (i, 1) := by
      simp [semidirectOrbitSystem]
    rw [heq]
    exact Subgroup.subset_normalClosure ⟨(i, 1), rfl⟩
  have hΦ₂ : Φ₂ (semidirectNormalWord φ (w i)) = 1 := by
    simp only [Φ₂, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr hmem, map_one]
  calc
    eval ι sol (w i) = Φ₁ (semidirectNormalWord φ (w i)) := by
      conv_lhs => rw [hwi]
      rfl
    _ = Φ₂ (semidirectNormalWord φ (w i)) := DFunLike.congr_fun hΦ _
    _ = 1 := hΦ₂

end SplitExtensionConstruction

section Witness

/-- Concrete non-vacuity witness for `isNonsingular_orbit_of_isNonsingular` and
`exists_semidirect_solution_of_trivial_quotient` on the non-abelian split metabelian group
`ℤ ⋊ ℤ` (with inversion action `(-1)^n`), using the Howie quasivariety of torsion-free abelian
groups and the single-variable equation `x ^ 2 * b⁻¹ = 1` over the base generator `b`. -/
theorem semidirectNonsingular_metabelian_witness :
    let B := Multiplicative ℤ
    let A := Multiplicative ℤ
    let φ : A →* MulAut B :=
      { toFun a :=
          if Even (Multiplicative.toAdd a) then 1
          else
            { toFun b := b⁻¹
              invFun b := b⁻¹
              left_inv b := inv_inv b
              right_inv b := inv_inv b
              map_mul' b₁ b₂ := mul_inv_rev b₁ b₂ |>.trans (mul_comm _ _) }
        map_one' := by
          ext b
          simp
        map_mul' a₁ a₂ := by
          ext b
          dsimp only [MulAut.mul_apply]
          have hadd : Even (Multiplicative.toAdd (a₁ * a₂)) ↔
              (Even (Multiplicative.toAdd a₁) ↔ Even (Multiplicative.toAdd a₂)) := by
            rw [toAdd_mul, Int.even_add]
          by_cases h₁ : Even (Multiplicative.toAdd a₁) <;>
            by_cases h₂ : Even (Multiplicative.toAdd a₂)
          · have h12 : Even (Multiplicative.toAdd (a₁ * a₂)) := hadd.mpr (iff_of_true h₁ h₂)
            simp [h₁, h₂, h12]
          · have h12 : ¬ Even (Multiplicative.toAdd (a₁ * a₂)) :=
              fun h ↦ h₂ ((hadd.mp h).mp h₁)
            simp [h₁, h₂, h12]
          · have h12 : ¬ Even (Multiplicative.toAdd (a₁ * a₂)) :=
              fun h ↦ h₁ ((hadd.mp h).mpr h₂)
            simp [h₁, h₂, h12]
          · have h12 : Even (Multiplicative.toAdd (a₁ * a₂)) := hadd.mpr (iff_of_false h₁ h₂)
            simp [h₁, h₂, h12] }
    let w : Unit → GX (B ⋊[φ] A) Unit := fun _ ↦
      (Monoid.Coprod.inr (FreeGroup.of ())) ^ 2 *
        (Monoid.Coprod.inl (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ))))⁻¹
    IsNonsingular w ∧
      (∀ i, Monoid.Coprod.lift SemidirectProduct.rightHom 1 (w i) = 1) ∧
      IsNonsingular (semidirectOrbitSystem φ w) ∧
      IsSolvableInClass
        (ClassExtension (fun (H : Type) [Group H] ↦ IsMulCommutative H ∧ IsMulTorsionFree H)
          (fun (H : Type) [Group H] ↦ IsMulCommutative H ∧ IsMulTorsionFree H)) w := by
  intro B A φ w
  have hw : IsNonsingular w := by
    rw [isNonsingular_unit_iff]
    dsimp [w]
    simp
  have htriv : ∀ i, Monoid.Coprod.lift SemidirectProduct.rightHom 1 (w i) = 1 := by
    intro i
    dsimp [w]
    simp
  have horbit : IsNonsingular (semidirectOrbitSystem φ w) :=
    isNonsingular_orbit_of_isNonsingular φ hw htriv
  have hKB : IsMulCommutative B ∧ IsMulTorsionFree B :=
    ⟨inferInstance, inferInstance⟩
  have hsol :=
    exists_semidirect_solution_of_trivial_quotient
      (K := fun (H : Type) [Group H] ↦ IsMulCommutative H ∧ IsMulTorsionFree H)
      isHowieQuasivariety_torsionFreeAbelian hKB φ hw htriv
  exact ⟨hw, htriv, horbit, hsol⟩

end Witness

end Papers.arxiv_2303_13240
