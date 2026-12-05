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

public import Papers.arxiv_2302_11620.Derivations

/-!
# The Universal Property of Secondary Derivations and Secondary Kähler Differentials

This file formalizes Section 4 (*The Universal Property*) of Kylie Bennett, Elizabeth Heil, and
Jacob Laubacher, *Secondary Hochschild cohomology and derivations* (`arXiv:2302.11620`,
`main.tex`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_11620.compSecondaryDerivation`: postcomposition of a secondary derivation
  with an `A`-linear map.
* `Papers.arxiv_2302_11620.secondaryKaehlerDerivation`: the canonical secondary derivation
  `B ⊗[k] A → SecondaryKaehlerDifferential k A B ε`.
* `Papers.arxiv_2302_11620.SecondaryDerivation.liftSecondaryKaehler`: universal factorization of
  any secondary derivation through `secondaryKaehlerDerivation`.
* `Papers.arxiv_2302_11620.IsUniversalSecondaryDerivationIn`,
  `Papers.arxiv_2302_11620.SecondaryDerivation.IsSecondaryKaehlerDifferential`: universal
  property of a secondary derivation and its bijective lift characterization.
* `Papers.arxiv_2302_11620.secondaryKaehlerDerivation_isUniversal`: universality of
  `secondaryKaehlerDerivation`.
* `Papers.arxiv_2302_11620.secondaryKaehlerHomEquivSecondaryDerivation`: `A`-linear isomorphism
  `(RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M) ≃ₗ[A] SecondaryDerivation k A B ε M`.
* `Papers.arxiv_2302_11620.baseEquivKaehler_comp_secondaryKaehlerHomEquiv`: reduction of the
  Hom-derivation isomorphism and universal property to classical Kähler differentials when `B = k`
  and `ε = Algebra.ofId k A`.
* `Papers.arxiv_2302_11620.polySecondaryKaehlerDifferential_d_X_sq_tmul_one_ne_zero`,
  `Papers.arxiv_2302_11620.nontrivial_polySecondaryKaehlerDifferential`: nontriviality of
  secondary Kähler differentials for `(k[X], k[X^2], ι)` over a characteristic-zero field `k`.

## Source correspondence

Corresponds to `main.tex`, Section 4:

* Definition 4.1: `IsUniversalSecondaryDerivationIn`,
  `SecondaryDerivation.IsSecondaryKaehlerDifferential`,
  `SecondaryDerivation.equivOfIsSecondaryKaehlerDifferential`,
  `SecondaryDerivation.existsUnique_linearEquiv_of_isSecondaryKaehlerDifferential`,
  `SecondaryDerivation.existsUnique_linearMap_of_isSecondaryKaehlerDifferential`,
  `isUniversalSecondaryDerivationIn_of_isSecondaryKaehlerDifferential`,
  `isUniversalSecondaryDerivationIn_iff_isSecondaryKaehlerDifferential`.
* Proposition 4.2: `secondaryKaehlerDerivation`,
  `secondaryKaehlerDerivation_existsUnique`, `secondaryKaehlerDerivation_isUniversal`.
* Proposition 4.3: `secondaryKaehlerHomEquivSecondaryDerivation`.
* Remark 4.4: `secondaryKaehlerDerivation_baseEquivKaehler`,
  `baseEquivKaehler_comp_secondaryKaehlerHomEquiv`,
  `baseEquivKaehler_arrowCongr_trans_kaehlerHomEquivDerivation`,
  `isSecondaryKaehlerDifferential_base_iff`, `isUniversalSecondaryDerivationIn_base_iff`.
* Remark 4.5: `polySecondaryKaehlerDifferential_d_X_sq_tmul_one_ne_zero`,
  `nontrivial_polySecondaryKaehlerDifferential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open TensorProduct

namespace Papers.arxiv_2302_11620

open scoped Polynomial

section CompositionAndLift

section Comp

variable {k A B M N P : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- Postcompose a secondary derivation `D : SecondaryDerivation k A B ε M` with an `A`-linear map
`f : M →ₗ[A] N`. -/
def compSecondaryDerivation (f : M →ₗ[A] N) (D : SecondaryDerivation k A B ε M) :
    SecondaryDerivation k A B ε N where
  toLinearMap := (f.restrictScalars k).comp D.toLinearMap
  map_mul' α β a b := by
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      SecondaryDerivation.coe_toLinearMap, SecondaryDerivation.map_tmul_mul, map_add, map_smul]
  map_two_tmul_one' α := by
    dsimp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      SecondaryDerivation.coe_toLinearMap]
    rw [← map_add, SecondaryDerivation.map_two_tmul_one]

/-- The underlying `k`-linear map of `compSecondaryDerivation f D`. -/
theorem compSecondaryDerivation_toLinearMap (f : M →ₗ[A] N)
    (D : SecondaryDerivation k A B ε M) :
    (compSecondaryDerivation f D).toLinearMap = (f.restrictScalars k).comp D.toLinearMap := by
  unfold compSecondaryDerivation
  rfl

@[simp]
theorem compSecondaryDerivation_apply (f : M →ₗ[A] N) (D : SecondaryDerivation k A B ε M)
    (x : B ⊗[k] A) :
    compSecondaryDerivation f D x = f (D x) := by
  change (compSecondaryDerivation f D).toLinearMap x = f (D x)
  rw [compSecondaryDerivation_toLinearMap]
  rfl

@[simp]
theorem compSecondaryDerivation_id (D : SecondaryDerivation k A B ε M) :
    compSecondaryDerivation (LinearMap.id : M →ₗ[A] M) D = D := by
  ext x
  simp

/-- Associativity of postcomposing a secondary derivation with `A`-linear maps. -/
theorem compSecondaryDerivation_comp (g : N →ₗ[A] P) (f : M →ₗ[A] N)
    (D : SecondaryDerivation k A B ε M) :
    compSecondaryDerivation (g.comp f) D =
      compSecondaryDerivation g (compSecondaryDerivation f D) := by
  ext x
  simp

end Comp

section Canonical

/-- The canonical secondary derivation
`B ⊗[k] A → RingTheory.SecondaryKaehlerDifferential k A B ε` sending `α ⊗ₜ a` to
`d ε (α ⊗ₜ a)`. -/
def secondaryKaehlerDerivation (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (ε : B →ₐ[k] A) :
    SecondaryDerivation k A B ε (RingTheory.SecondaryKaehlerDifferential k A B ε) where
  toLinearMap := RingTheory.SecondaryKaehlerDifferential.d ε
  map_mul' α β a b := RingTheory.SecondaryKaehlerDifferential.d_tmul_mul ε α β a b
  map_two_tmul_one' α := RingTheory.SecondaryKaehlerDifferential.d_two_tmul_one ε α

/-- The underlying `k`-linear map of `secondaryKaehlerDerivation k A B ε`. -/
theorem secondaryKaehlerDerivation_toLinearMap {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (ε : B →ₐ[k] A) :
    (secondaryKaehlerDerivation k A B ε).toLinearMap =
      RingTheory.SecondaryKaehlerDifferential.d ε := by
  unfold secondaryKaehlerDerivation
  rfl

@[simp]
theorem secondaryKaehlerDerivation_apply {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (ε : B →ₐ[k] A) (x : B ⊗[k] A) :
    secondaryKaehlerDerivation k A B ε x = RingTheory.SecondaryKaehlerDifferential.d ε x := by
  change (secondaryKaehlerDerivation k A B ε).toLinearMap x =
    RingTheory.SecondaryKaehlerDifferential.d ε x
  rw [secondaryKaehlerDerivation_toLinearMap]

end Canonical

namespace SecondaryDerivation

variable {k A B M N : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Lift a secondary derivation `D : SecondaryDerivation k A B ε M` to an `A`-linear map
`RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M`. -/
def liftSecondaryKaehler (D : SecondaryDerivation k A B ε M) :
    RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M :=
  RingTheory.SecondaryKaehlerDifferential.lift D.toLinearMap D.map_mul_tensor D.map_two_tmul_one

/-- Definitional unfolding of `SecondaryDerivation.liftSecondaryKaehler`. -/
theorem liftSecondaryKaehler_def (D : SecondaryDerivation k A B ε M) :
    D.liftSecondaryKaehler =
      RingTheory.SecondaryKaehlerDifferential.lift D.toLinearMap D.map_mul_tensor
        D.map_two_tmul_one := by
  unfold liftSecondaryKaehler
  rfl

@[simp]
theorem liftSecondaryKaehler_d (D : SecondaryDerivation k A B ε M) (x : B ⊗[k] A) :
    D.liftSecondaryKaehler (RingTheory.SecondaryKaehlerDifferential.d ε x) = D x := by
  rw [liftSecondaryKaehler_def]
  exact RingTheory.SecondaryKaehlerDifferential.lift_d D.toLinearMap D.map_mul_tensor
    D.map_two_tmul_one x

@[simp]
theorem liftSecondaryKaehler_secondaryKaehlerDerivation :
    (secondaryKaehlerDerivation k A B ε).liftSecondaryKaehler = LinearMap.id := by
  apply RingTheory.SecondaryKaehlerDifferential.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  simp

@[simp]
theorem liftSecondaryKaehler_compSecondaryDerivation (f : M →ₗ[A] N)
    (D : SecondaryDerivation k A B ε M) :
    (compSecondaryDerivation f D).liftSecondaryKaehler = f.comp D.liftSecondaryKaehler := by
  apply RingTheory.SecondaryKaehlerDifferential.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  simp

end SecondaryDerivation

section LiftComp

variable {k A B M : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

@[simp]
theorem compSecondaryDerivation_liftSecondaryKaehler (D : SecondaryDerivation k A B ε M) :
    compSecondaryDerivation D.liftSecondaryKaehler (secondaryKaehlerDerivation k A B ε) = D := by
  ext x
  simp

end LiftComp

end CompositionAndLift

section UniversalProperty

section UniversalDef

universe v u₁ u₂ u₃ u₄

variable {k : Type u₁} {A : Type u₂} {B : Type u₃} {M : Type u₄}
variable [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable {ε : B →ₐ[k] A}
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- A secondary derivation `D : SecondaryDerivation k A B ε M` is universal for target modules in
universe `v` if every secondary derivation `δ : SecondaryDerivation k A B ε N` into an `A`-module
`N : Type v` factors uniquely as `compSecondaryDerivation φ D = δ` for an `A`-linear map
`φ : M →ₗ[A] N`. -/
def IsUniversalSecondaryDerivationIn (D : SecondaryDerivation k A B ε M) : Prop :=
  ∀ (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (δ : SecondaryDerivation k A B ε N), ∃! φ : M →ₗ[A] N, compSecondaryDerivation φ D = δ

/-- Definitional unfolding of `IsUniversalSecondaryDerivationIn`. -/
theorem isUniversalSecondaryDerivationIn_def (D : SecondaryDerivation k A B ε M) :
    IsUniversalSecondaryDerivationIn.{v} D =
      (∀ (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
        (δ : SecondaryDerivation k A B ε N), ∃! φ : M →ₗ[A] N, compSecondaryDerivation φ D = δ) :=
  by
  unfold IsUniversalSecondaryDerivationIn
  rfl

/-- Characterization of `IsUniversalSecondaryDerivationIn`. -/
theorem isUniversalSecondaryDerivationIn_iff (D : SecondaryDerivation k A B ε M) :
    IsUniversalSecondaryDerivationIn.{v} D ↔
      ∀ (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
        (δ : SecondaryDerivation k A B ε N), ∃! φ : M →ₗ[A] N, compSecondaryDerivation φ D = δ := by
  rw [isUniversalSecondaryDerivationIn_def]

/-- Extract the unique `A`-linear factorization of a secondary derivation through a universal
secondary derivation. -/
theorem IsUniversalSecondaryDerivationIn.existsUnique {D : SecondaryDerivation k A B ε M}
    (hD : IsUniversalSecondaryDerivationIn.{v} D)
    (N : Type v) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (δ : SecondaryDerivation k A B ε N) :
    ∃! φ : M →ₗ[A] N, compSecondaryDerivation φ D = δ :=
  (isUniversalSecondaryDerivationIn_iff D).mp hD N δ

end UniversalDef

namespace SecondaryDerivation

section IsSecondaryKaehler

variable {k A B M M₁ M₂ N : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup M₁] [Module k M₁] [Module A M₁] [IsScalarTower k A M₁]
  [AddCommGroup M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- A secondary derivation `D : SecondaryDerivation k A B ε M` is a secondary Kähler differential
when its canonical lift `D.liftSecondaryKaehler` is bijective. -/
def IsSecondaryKaehlerDifferential (D : SecondaryDerivation k A B ε M) : Prop :=
  Function.Bijective D.liftSecondaryKaehler

/-- Definitional unfolding of `SecondaryDerivation.IsSecondaryKaehlerDifferential`. -/
theorem isSecondaryKaehlerDifferential_def (D : SecondaryDerivation k A B ε M) :
    D.IsSecondaryKaehlerDifferential = Function.Bijective D.liftSecondaryKaehler := by
  unfold IsSecondaryKaehlerDifferential
  rfl

/-- Characterization of `SecondaryDerivation.IsSecondaryKaehlerDifferential`. -/
theorem isSecondaryKaehlerDifferential_iff (D : SecondaryDerivation k A B ε M) :
    D.IsSecondaryKaehlerDifferential ↔ Function.Bijective D.liftSecondaryKaehler := by
  rw [isSecondaryKaehlerDifferential_def]

namespace IsSecondaryKaehlerDifferential

/-- The `A`-linear equivalence `RingTheory.SecondaryKaehlerDifferential k A B ε ≃ₗ[A] M` induced
by a universal secondary derivation `D` satisfying `D.IsSecondaryKaehlerDifferential`. -/
def secondaryKaehlerEquiv {D : SecondaryDerivation k A B ε M}
    (hD : D.IsSecondaryKaehlerDifferential) :
    RingTheory.SecondaryKaehlerDifferential k A B ε ≃ₗ[A] M :=
  LinearEquiv.ofBijective D.liftSecondaryKaehler ((isSecondaryKaehlerDifferential_iff D).mp hD)

/-- Definitional unfolding of `secondaryKaehlerEquiv`. -/
theorem secondaryKaehlerEquiv_def {D : SecondaryDerivation k A B ε M}
    (hD : D.IsSecondaryKaehlerDifferential) :
    hD.secondaryKaehlerEquiv =
      LinearEquiv.ofBijective D.liftSecondaryKaehler
        ((isSecondaryKaehlerDifferential_iff D).mp hD) := by
  unfold secondaryKaehlerEquiv
  rfl

theorem secondaryKaehlerEquiv_apply {D : SecondaryDerivation k A B ε M}
    (hD : D.IsSecondaryKaehlerDifferential)
    (ω : RingTheory.SecondaryKaehlerDifferential k A B ε) :
    hD.secondaryKaehlerEquiv ω = D.liftSecondaryKaehler ω := by
  rw [secondaryKaehlerEquiv_def]
  rfl

@[simp]
theorem secondaryKaehlerEquiv_d {D : SecondaryDerivation k A B ε M}
    (hD : D.IsSecondaryKaehlerDifferential) (x : B ⊗[k] A) :
    hD.secondaryKaehlerEquiv (RingTheory.SecondaryKaehlerDifferential.d ε x) = D x := by
  rw [secondaryKaehlerEquiv_apply, liftSecondaryKaehler_d]

@[simp]
theorem secondaryKaehlerEquiv_symm_apply_d {D : SecondaryDerivation k A B ε M}
    (hD : D.IsSecondaryKaehlerDifferential) (x : B ⊗[k] A) :
    hD.secondaryKaehlerEquiv.symm (D x) = RingTheory.SecondaryKaehlerDifferential.d ε x := by
  rw [← hD.secondaryKaehlerEquiv_d x, LinearEquiv.symm_apply_apply]

/-- Two `A`-linear maps out of a secondary Kähler differential module agree whenever their
postcompositions with `D` agree. -/
theorem hom_ext {D : SecondaryDerivation k A B ε M} (hD : D.IsSecondaryKaehlerDifferential)
    {f g : M →ₗ[A] N} (h : compSecondaryDerivation f D = compSecondaryDerivation g D) :
    f = g := by
  have hcomp : f.comp hD.secondaryKaehlerEquiv.toLinearMap =
      g.comp hD.secondaryKaehlerEquiv.toLinearMap := by
    apply RingTheory.SecondaryKaehlerDifferential.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    change f (hD.secondaryKaehlerEquiv (RingTheory.SecondaryKaehlerDifferential.d ε x)) =
      g (hD.secondaryKaehlerEquiv (RingTheory.SecondaryKaehlerDifferential.d ε x))
    rw [hD.secondaryKaehlerEquiv_d]
    exact DFunLike.congr_fun h x
  ext m
  have hm := LinearMap.congr_fun hcomp (hD.secondaryKaehlerEquiv.symm m)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    using hm

/-- Unique factorization of any secondary derivation `δ : SecondaryDerivation k A B ε N` through
`D` when `D.IsSecondaryKaehlerDifferential`. -/
theorem existsUnique_linearMap {D : SecondaryDerivation k A B ε M}
    (hD : D.IsSecondaryKaehlerDifferential) (δ : SecondaryDerivation k A B ε N) :
    ∃! φ : M →ₗ[A] N, compSecondaryDerivation φ D = δ := by
  refine ⟨δ.liftSecondaryKaehler.comp hD.secondaryKaehlerEquiv.symm.toLinearMap, ?_, ?_⟩
  · ext x
    simp
  · intro φ hφ
    apply hD.hom_ext
    rw [hφ]
    ext x
    simp

end IsSecondaryKaehlerDifferential

/-- Canonical `A`-linear isomorphism between two modules carrying secondary Kähler differentials
for the same triple `(A, B, ε)`. -/
def equivOfIsSecondaryKaehlerDifferential {D₁ : SecondaryDerivation k A B ε M₁}
    {D₂ : SecondaryDerivation k A B ε M₂} (hD₁ : D₁.IsSecondaryKaehlerDifferential)
    (hD₂ : D₂.IsSecondaryKaehlerDifferential) : M₁ ≃ₗ[A] M₂ :=
  hD₁.secondaryKaehlerEquiv.symm.trans hD₂.secondaryKaehlerEquiv

/-- Definitional unfolding of `equivOfIsSecondaryKaehlerDifferential`. -/
theorem equivOfIsSecondaryKaehlerDifferential_def {D₁ : SecondaryDerivation k A B ε M₁}
    {D₂ : SecondaryDerivation k A B ε M₂} (hD₁ : D₁.IsSecondaryKaehlerDifferential)
    (hD₂ : D₂.IsSecondaryKaehlerDifferential) :
    equivOfIsSecondaryKaehlerDifferential hD₁ hD₂ =
      hD₁.secondaryKaehlerEquiv.symm.trans hD₂.secondaryKaehlerEquiv := by
  unfold equivOfIsSecondaryKaehlerDifferential
  rfl

@[simp]
theorem equivOfIsSecondaryKaehlerDifferential_apply_d {D₁ : SecondaryDerivation k A B ε M₁}
    {D₂ : SecondaryDerivation k A B ε M₂} (hD₁ : D₁.IsSecondaryKaehlerDifferential)
    (hD₂ : D₂.IsSecondaryKaehlerDifferential) (x : B ⊗[k] A) :
    equivOfIsSecondaryKaehlerDifferential hD₁ hD₂ (D₁ x) = D₂ x := by
  rw [equivOfIsSecondaryKaehlerDifferential_def, LinearEquiv.trans_apply,
    hD₁.secondaryKaehlerEquiv_symm_apply_d, hD₂.secondaryKaehlerEquiv_d]

/-- Postcomposing `D₁` with `equivOfIsSecondaryKaehlerDifferential hD₁ hD₂` yields `D₂`. -/
@[simp]
theorem compSecondaryDerivation_equivOfIsSecondaryKaehlerDifferential
    {D₁ : SecondaryDerivation k A B ε M₁} {D₂ : SecondaryDerivation k A B ε M₂}
    (hD₁ : D₁.IsSecondaryKaehlerDifferential) (hD₂ : D₂.IsSecondaryKaehlerDifferential) :
    compSecondaryDerivation (equivOfIsSecondaryKaehlerDifferential hD₁ hD₂).toLinearMap D₁ =
      D₂ := by
  ext x
  simp

/-- The inverse of `equivOfIsSecondaryKaehlerDifferential hD₁ hD₂` is
`equivOfIsSecondaryKaehlerDifferential hD₂ hD₁`. -/
theorem equivOfIsSecondaryKaehlerDifferential_symm
    {D₁ : SecondaryDerivation k A B ε M₁} {D₂ : SecondaryDerivation k A B ε M₂}
    (hD₁ : D₁.IsSecondaryKaehlerDifferential) (hD₂ : D₂.IsSecondaryKaehlerDifferential) :
    (equivOfIsSecondaryKaehlerDifferential hD₁ hD₂).symm =
      equivOfIsSecondaryKaehlerDifferential hD₂ hD₁ := by
  rw [equivOfIsSecondaryKaehlerDifferential_def, equivOfIsSecondaryKaehlerDifferential_def]
  rfl

/-- Unique `A`-linear isomorphism intertwining two secondary Kähler differentials for `(A, B, ε)`.
-/
theorem existsUnique_linearEquiv_of_isSecondaryKaehlerDifferential
    {D₁ : SecondaryDerivation k A B ε M₁} {D₂ : SecondaryDerivation k A B ε M₂}
    (hD₁ : D₁.IsSecondaryKaehlerDifferential) (hD₂ : D₂.IsSecondaryKaehlerDifferential) :
    ∃! e : M₁ ≃ₗ[A] M₂, compSecondaryDerivation e.toLinearMap D₁ = D₂ := by
  refine ⟨equivOfIsSecondaryKaehlerDifferential hD₁ hD₂,
    compSecondaryDerivation_equivOfIsSecondaryKaehlerDifferential hD₁ hD₂, ?_⟩
  intro e he
  ext m
  have hm := hD₁.hom_ext
    (he.trans (compSecondaryDerivation_equivOfIsSecondaryKaehlerDifferential hD₁ hD₂).symm)
  exact LinearMap.congr_fun hm m

/-- Unique `A`-linear map factoring any secondary derivation `D₂` through a secondary Kähler
differential `D₁`. -/
theorem existsUnique_linearMap_of_isSecondaryKaehlerDifferential
    {D₁ : SecondaryDerivation k A B ε M₁} (hD₁ : D₁.IsSecondaryKaehlerDifferential)
    (D₂ : SecondaryDerivation k A B ε M₂) :
    ∃! φ : M₁ →ₗ[A] M₂, compSecondaryDerivation φ D₁ = D₂ :=
  hD₁.existsUnique_linearMap D₂

end IsSecondaryKaehler

end SecondaryDerivation

section UniverseEquivalence

universe v u₁ u₂ u₃ u₄

variable {k : Type u₁} {A : Type u₂} {B : Type u₃} {M : Type u₄}
variable [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable {ε : B →ₐ[k] A}
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Every secondary derivation satisfying `SecondaryDerivation.IsSecondaryKaehlerDifferential` is
universal in every target universe `v`. -/
theorem isUniversalSecondaryDerivationIn_of_isSecondaryKaehlerDifferential
    {D : SecondaryDerivation k A B ε M} (hD : D.IsSecondaryKaehlerDifferential) :
    IsUniversalSecondaryDerivationIn.{v} D := by
  rw [isUniversalSecondaryDerivationIn_iff]
  exact fun _ _ _ _ _ δ ↦ hD.existsUnique_linearMap δ

end UniverseEquivalence

section SameUniverse

universe u

variable {k : Type*} {A B M : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- When `A`, `B`, and `M` live in the same universe `u`, `IsUniversalSecondaryDerivationIn.{u} D`
is equivalent to `D.IsSecondaryKaehlerDifferential`. -/
theorem isUniversalSecondaryDerivationIn_iff_isSecondaryKaehlerDifferential
    (D : SecondaryDerivation k A B ε M) :
    IsUniversalSecondaryDerivationIn.{u} D ↔ D.IsSecondaryKaehlerDifferential := by
  constructor
  · intro hD
    obtain ⟨φ, hφ, -⟩ :=
      hD.existsUnique (RingTheory.SecondaryKaehlerDifferential k A B ε)
        (secondaryKaehlerDerivation k A B ε)
    have hid₁ : D.liftSecondaryKaehler.comp φ = LinearMap.id := by
      have huniq := hD.existsUnique M D
      have hL : compSecondaryDerivation (D.liftSecondaryKaehler.comp φ) D = D := by
        rw [compSecondaryDerivation_comp, hφ, compSecondaryDerivation_liftSecondaryKaehler]
      have hR : compSecondaryDerivation (LinearMap.id : M →ₗ[A] M) D = D :=
        compSecondaryDerivation_id D
      exact huniq.unique hL hR
    have hid₂ : φ.comp D.liftSecondaryKaehler = LinearMap.id := by
      apply RingTheory.SecondaryKaehlerDifferential.hom_ext
      refine LinearMap.ext fun x ↦ ?_
      change φ (D.liftSecondaryKaehler (RingTheory.SecondaryKaehlerDifferential.d ε x)) =
        RingTheory.SecondaryKaehlerDifferential.d ε x
      rw [D.liftSecondaryKaehler_d]
      exact DFunLike.congr_fun hφ x
    rw [SecondaryDerivation.isSecondaryKaehlerDifferential_iff, Function.bijective_iff_has_inverse]
    exact ⟨φ, fun ω ↦ LinearMap.congr_fun hid₂ ω, fun m ↦ LinearMap.congr_fun hid₁ m⟩
  · exact isUniversalSecondaryDerivationIn_of_isSecondaryKaehlerDifferential

end SameUniverse

section CanonicalUniversality

section CanonicalExistsUnique

variable {k A B M : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {ε : B →ₐ[k] A}
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Every secondary derivation `δ : SecondaryDerivation k A B ε M` factors uniquely through
`secondaryKaehlerDerivation k A B ε` via an `A`-linear map out of
`RingTheory.SecondaryKaehlerDifferential k A B ε`. -/
theorem secondaryKaehlerDerivation_existsUnique (δ : SecondaryDerivation k A B ε M) :
    ∃! φ : RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M,
      compSecondaryDerivation φ (secondaryKaehlerDerivation k A B ε) = δ := by
  refine ⟨δ.liftSecondaryKaehler, compSecondaryDerivation_liftSecondaryKaehler δ, ?_⟩
  intro φ hφ
  apply RingTheory.SecondaryKaehlerDifferential.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  change φ (secondaryKaehlerDerivation k A B ε x) =
    δ.liftSecondaryKaehler (RingTheory.SecondaryKaehlerDifferential.d ε x)
  rw [← compSecondaryDerivation_apply φ (secondaryKaehlerDerivation k A B ε) x,
    DFunLike.congr_fun hφ x, δ.liftSecondaryKaehler_d]

end CanonicalExistsUnique

section CanonicalIsUniversal

universe v u₁ u₂ u₃

/-- The canonical secondary derivation `secondaryKaehlerDerivation k A B ε` satisfies both
`SecondaryDerivation.IsSecondaryKaehlerDifferential` and `IsUniversalSecondaryDerivationIn`. -/
theorem secondaryKaehlerDerivation_isUniversal (k : Type u₁) (A : Type u₂) (B : Type u₃)
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (ε : B →ₐ[k] A) :
    (secondaryKaehlerDerivation k A B ε).IsSecondaryKaehlerDifferential ∧
      IsUniversalSecondaryDerivationIn.{v} (secondaryKaehlerDerivation k A B ε) := by
  have hsk : (secondaryKaehlerDerivation k A B ε).IsSecondaryKaehlerDifferential := by
    rw [SecondaryDerivation.isSecondaryKaehlerDifferential_iff,
      SecondaryDerivation.liftSecondaryKaehler_secondaryKaehlerDerivation]
    exact Function.bijective_id
  exact ⟨hsk, isUniversalSecondaryDerivationIn_of_isSecondaryKaehlerDifferential hsk⟩

end CanonicalIsUniversal

end CanonicalUniversality

end UniversalProperty

section HomEquiv

section HomEquivDef

variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (ε : B →ₐ[k] A) (M : Type*) [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

/-- Canonical `A`-linear isomorphism
`(RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M) ≃ₗ[A] SecondaryDerivation k A B ε M`
given by postcomposition with `secondaryKaehlerDerivation k A B ε`. -/
def secondaryKaehlerHomEquivSecondaryDerivation :
    (RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M) ≃ₗ[A]
      SecondaryDerivation k A B ε M where
  toFun f := compSecondaryDerivation f (secondaryKaehlerDerivation k A B ε)
  invFun D := D.liftSecondaryKaehler
  map_add' f g := by
    ext x
    simp
  map_smul' a f := by
    ext x
    simp
  left_inv f := by
    apply RingTheory.SecondaryKaehlerDifferential.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    simp
  right_inv D := compSecondaryDerivation_liftSecondaryKaehler D

end HomEquivDef

section HomEquivSimp

variable {k A B M : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {ε : B →ₐ[k] A} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

@[simp]
theorem secondaryKaehlerHomEquivSecondaryDerivation_apply
    (f : RingTheory.SecondaryKaehlerDifferential k A B ε →ₗ[A] M) :
    secondaryKaehlerHomEquivSecondaryDerivation k A B ε M f =
      compSecondaryDerivation f (secondaryKaehlerDerivation k A B ε) := by
  unfold secondaryKaehlerHomEquivSecondaryDerivation
  rfl

@[simp]
theorem secondaryKaehlerHomEquivSecondaryDerivation_symm_apply
    (D : SecondaryDerivation k A B ε M) :
    (secondaryKaehlerHomEquivSecondaryDerivation k A B ε M).symm D =
      D.liftSecondaryKaehler := by
  unfold secondaryKaehlerHomEquivSecondaryDerivation
  rfl

end HomEquivSimp

end HomEquiv

section BaseReduction

section BaseCanonical

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- In the base case `B = k` and `ε = Algebra.ofId k A`, postcomposing
`secondaryKaehlerDerivation` with `RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler` yields
`KaehlerDifferential.D k A` under `SecondaryDerivation.baseEquivDerivation`. -/
theorem secondaryKaehlerDerivation_baseEquivKaehler :
    SecondaryDerivation.baseEquivDerivation
        (compSecondaryDerivation
          RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler.toLinearMap
          (secondaryKaehlerDerivation k A k (Algebra.ofId k A))) =
      KaehlerDifferential.D k A := by
  ext a
  simp

end BaseCanonical

section BaseHomEquiv

variable {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Postcomposition commutes with `SecondaryDerivation.baseEquivDerivation` in the base case
`B = k`, `ε = Algebra.ofId k A`. -/
theorem baseEquivDerivation_compSecondaryDerivation (f : M →ₗ[A] N)
    (D : SecondaryDerivation k A k (Algebra.ofId k A) M) :
    SecondaryDerivation.baseEquivDerivation (compSecondaryDerivation f D) =
      f.compDer (SecondaryDerivation.baseEquivDerivation D) := by
  ext a
  simp

/-- In the base case `B = k` and `ε = Algebra.ofId k A`, `SecondaryDerivation.baseEquivDerivation`
intertwines `secondaryKaehlerHomEquivSecondaryDerivation` with `kaehlerHomEquivDerivation` via
precomposition with `RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler.symm`. -/
theorem baseEquivKaehler_comp_secondaryKaehlerHomEquiv
    (f : RingTheory.SecondaryKaehlerDifferential k A k (Algebra.ofId k A) →ₗ[A] M) :
    SecondaryDerivation.baseEquivDerivation
        (secondaryKaehlerHomEquivSecondaryDerivation k A k (Algebra.ofId k A) M f) =
      kaehlerHomEquivDerivation k A M
        (f.comp RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler.symm.toLinearMap) := by
  ext a
  simp

/-- Bundled `A`-linear equivalence identity comparing `secondaryKaehlerHomEquivSecondaryDerivation`
and `kaehlerHomEquivDerivation` when `B = k` and `ε = Algebra.ofId k A`. -/
theorem baseEquivKaehler_arrowCongr_trans_kaehlerHomEquivDerivation :
    (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler.arrowCongr
      (LinearEquiv.refl A M)).trans (kaehlerHomEquivDerivation k A M) =
      (secondaryKaehlerHomEquivSecondaryDerivation k A k (Algebra.ofId k A) M).trans
        SecondaryDerivation.baseEquivDerivation := by
  ext f a
  simp

/-- In the base case `B = k` and `ε = Algebra.ofId k A`, precomposing `D.liftSecondaryKaehler`
with `baseEquivKaehler.symm` recovers the classical Kähler lift of
`SecondaryDerivation.baseEquivDerivation D`. -/
theorem liftSecondaryKaehler_comp_baseEquivKaehler_symm
    (D : SecondaryDerivation k A k (Algebra.ofId k A) M) :
    D.liftSecondaryKaehler.comp
        RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler.symm.toLinearMap =
      (kaehlerHomEquivDerivation k A M).symm (SecondaryDerivation.baseEquivDerivation D) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  simp

/-- In the base case `B = k` and `ε = Algebra.ofId k A`, `D.liftSecondaryKaehler` factors as the
classical Kähler lift of `SecondaryDerivation.baseEquivDerivation D` precomposed with
`baseEquivKaehler`. -/
theorem liftSecondaryKaehler_eq_liftKaehlerDifferential_comp_baseEquivKaehler
    (D : SecondaryDerivation k A k (Algebra.ofId k A) M) :
    D.liftSecondaryKaehler =
      (SecondaryDerivation.baseEquivDerivation D).liftKaehlerDifferential.comp
        RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler.toLinearMap := by
  apply RingTheory.SecondaryKaehlerDifferential.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    change D.liftSecondaryKaehler
        (RingTheory.SecondaryKaehlerDifferential.d (Algebra.ofId k A) (r ⊗ₜ[k] a)) =
      (SecondaryDerivation.baseEquivDerivation D).liftKaehlerDifferential
        (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
          (RingTheory.SecondaryKaehlerDifferential.d (Algebra.ofId k A) (r ⊗ₜ[k] a)))
    rw [D.liftSecondaryKaehler_d, RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler_d,
      LinearMap.map_smul_of_tower, Derivation.liftKaehlerDifferential_comp_D,
      SecondaryDerivation.baseEquivDerivation_apply, ← D.map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  | add x y hx hy =>
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      map_add] at hx hy ⊢
    rw [hx, hy]

/-- Under `B = k` and `ε = Algebra.ofId k A`, a secondary derivation is a secondary Kähler
differential if and only if its associated ordinary derivation is a Kähler differential. -/
theorem isSecondaryKaehlerDifferential_base_iff
    (D : SecondaryDerivation k A k (Algebra.ofId k A) M) :
    D.IsSecondaryKaehlerDifferential ↔
      (SecondaryDerivation.baseEquivDerivation D).IsKaehlerDifferential := by
  rw [SecondaryDerivation.isSecondaryKaehlerDifferential_iff,
    liftSecondaryKaehler_eq_liftKaehlerDifferential_comp_baseEquivKaehler,
    Derivation.isKaehlerDifferential_iff]
  change Function.Bijective
      ((SecondaryDerivation.baseEquivDerivation D).liftKaehlerDifferential ∘
        RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler) ↔
    Function.Bijective (SecondaryDerivation.baseEquivDerivation D).liftKaehlerDifferential
  exact (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
    (R := k) (A := A)).bijective.of_comp_iff _

end BaseHomEquiv

section BaseUniversal

universe v u₁ u₂ u₃

variable {k : Type u₁} {A : Type u₂} {M : Type u₃} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Under `B = k` and `ε = Algebra.ofId k A`, universality of a secondary derivation in target
universe `v` reduces to universality of the corresponding ordinary derivation in universe `v`. -/
theorem isUniversalSecondaryDerivationIn_base_iff
    (D : SecondaryDerivation k A k (Algebra.ofId k A) M) :
    IsUniversalSecondaryDerivationIn.{v} D ↔
      IsUniversalDerivationIn.{v} (SecondaryDerivation.baseEquivDerivation D) := by
  rw [isUniversalSecondaryDerivationIn_iff, isUniversalDerivationIn_iff]
  constructor
  · intro h N _ _ _ _ δ
    obtain ⟨φ, hφ, huniq⟩ := h N (SecondaryDerivation.baseEquivDerivation.symm δ)
    refine ⟨φ, ?_, ?_⟩
    · have h' := congrArg SecondaryDerivation.baseEquivDerivation hφ
      simpa [baseEquivDerivation_compSecondaryDerivation] using h'
    · intro ψ hψ
      apply huniq
      apply SecondaryDerivation.baseEquivDerivation.injective
      rw [baseEquivDerivation_compSecondaryDerivation, hψ, LinearEquiv.apply_symm_apply]
  · intro h N _ _ _ _ δ
    obtain ⟨φ, hφ, huniq⟩ := h N (SecondaryDerivation.baseEquivDerivation δ)
    refine ⟨φ, ?_, ?_⟩
    · apply SecondaryDerivation.baseEquivDerivation.injective
      rw [baseEquivDerivation_compSecondaryDerivation, hφ]
    · intro ψ hψ
      apply huniq
      rw [← baseEquivDerivation_compSecondaryDerivation, hψ]

end BaseUniversal

end BaseReduction

section PolynomialNontriviality

/-- Explicit generator non-vanishing for the secondary Kähler differentials of
`(k[X], k[X^2], ι)` over a characteristic-zero field `k`, obtained via
`secondaryKaehlerHomEquivSecondaryDerivation.symm (polySecondaryDerivation k)`. -/
theorem polySecondaryKaehlerDifferential_d_X_sq_tmul_one_ne_zero
    (k : Type*) [Field k] [CharZero k] :
    RingTheory.SecondaryKaehlerDifferential.d (polyEvenInclusion k)
      (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] (1 : k[X])) ≠ 0 := by
  let φ :
      RingTheory.SecondaryKaehlerDifferential k k[X] (polyEvenSubalgebra k)
        (polyEvenInclusion k) →ₗ[k[X]] k[X] :=
    (secondaryKaehlerHomEquivSecondaryDerivation k k[X] (polyEvenSubalgebra k)
      (polyEvenInclusion k) k[X]).symm (polySecondaryDerivation k)
  intro hzero
  have hval :
      φ (RingTheory.SecondaryKaehlerDifferential.d (polyEvenInclusion k)
        (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] (1 : k[X]))) = 0 := by
    rw [hzero, map_zero]
  have hpoly :
      φ (RingTheory.SecondaryKaehlerDifferential.d (polyEvenInclusion k)
        (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] (1 : k[X]))) =
        Polynomial.X := by
    change (secondaryKaehlerHomEquivSecondaryDerivation k k[X] (polyEvenSubalgebra k)
        (polyEvenInclusion k) k[X] φ)
        (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] (1 : k[X])) =
      Polynomial.X
    dsimp [φ]
    rw [LinearEquiv.apply_symm_apply, polySecondaryDerivation_X_sq_tmul_one]
  exact Polynomial.X_ne_zero (hpoly.symm.trans hval)

/-- Over any field `k` of characteristic zero, the module of secondary Kähler differentials
for `(k[X], k[X^2], ι)` is nontrivial. -/
theorem nontrivial_polySecondaryKaehlerDifferential (k : Type*) [Field k] [CharZero k] :
    Nontrivial
      (RingTheory.SecondaryKaehlerDifferential k k[X] (polyEvenSubalgebra k)
        (polyEvenInclusion k)) :=
  ⟨⟨RingTheory.SecondaryKaehlerDifferential.d (polyEvenInclusion k)
      (⟨Polynomial.X ^ 2, X_sq_mem_polyEvenSubalgebra k⟩ ⊗ₜ[k] (1 : k[X])),
    0, polySecondaryKaehlerDifferential_d_X_sq_tmul_one_ne_zero k⟩⟩

end PolynomialNontriviality

end Papers.arxiv_2302_11620
