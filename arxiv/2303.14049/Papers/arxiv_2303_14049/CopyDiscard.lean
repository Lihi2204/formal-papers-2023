module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fritz, Fabio Gadducci, Paolo
   Perrone, Davide Trotta, "Weakly Markov categories and weakly affine monads",
   arXiv:2303.14049, https://arxiv.org/abs/2303.14049, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.16. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.14049/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
public import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
public import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Conv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Copy-Discard Categories, Weakly Markov Categories, and Conditional Independence

This module develops the categorical theory of copy-discard (gs-monoidal) categories, Markov
categories, weakly Markov categories, the commutative monoid (and group) of effects, free scaling
actions of effects on hom-sets, normalization of morphisms, and conditional independence of tuples
of outputs under standard Lean axioms.

## Main declarations

* `IsCopyable`, `IsDiscardable`: copyable (functional) and discardable (full) morphisms in a
  copy-discard category, together with their equivalence with `CategoryTheory.Deterministic`.
* `tensorDiagFunctor`: the diagonal endofunctor `X ↦ X ⊗ X` on a monoidal category.
* `exists_cartesianMonoidalCategory_iff_forall_isCopyable_and_isDiscardable`,
  `forall_isCopyable_and_isDiscardable_iff_copy_and_discard_natural`,
  `exists_cartesianMonoidalCategory_iff_copy_and_discard_natural`: Fox's three-way equivalence
  characterizing cartesian monoidal copy-discard categories.
* `exists_markovCategory_iff_forall_isDiscardable`, `exists_markovCategory_iff_isTerminal_unit`,
  `exists_markovCategory_iff_discard_natural`: three-way characterization of when a copy-discard
  category extends to `CategoryTheory.MarkovCategory`.
* `State`, `Effect`, `instCommMonoidEffect`, `effectConvMulEquiv`: states `𝟙_ C ⟶ X` and effects
  `X ⟶ 𝟙_ C`, the canonical commutative monoid structure on `Effect X`, and its multiplicative
  equivalence with the convolution monoid `Conv X (𝟙_ C)`.
* `Effect.precomp`, `Effect.precompMonoidHom`, `instMulActionEffectHom`, `copyProd`:
  functoriality of effects under deterministic morphisms, the action of `Effect X` on `X ⟶ Y`,
  and the copy-product `(f, g) ↦ Δ[X] ≫ (f ⊗ₘ g)`.
* `IsWeaklyMarkov`, `instCommGroupEffect`, `EffectEquiv`, `mass`, `normalize`,
  `existsUnique_isDiscardable_and_effectEquiv`: weakly Markov categories, freeness of the effect
  action, mass of a morphism, and unique discardable normalization.
* `tensorTuple`, `copyProdTuple`, `projTuple`, `marginal`, `ExhibitsCondIndep`,
  `ExhibitsCondIndep₂`, `ExhibitsCondIndep₃`: `n`-ary tensor products, copy-products, marginals,
  and conditional independence in copy-discard categories.

## Source correspondence

Formalizes material from Tobias Fritz, Fabio Gadducci, Paolo Perrone, and Davide Trotta,
*Weakly Markov categories and weakly affine monads*, `arXiv:2303.14049`:
* Section 2.1: Definition 2.4 (`CopyDiscardCategory`), Definition 2.5 (`IsCopyable`,
  `IsDiscardable`, `isCopyable_and_isDiscardable_iff_deterministic`), Remark 2.7 /
  `\label{cartesiancase}` (Fox's three-way equivalence), Definition 2.10 (`MarkovCategory` and
  its three-way characterization).
* Section 3.1 (`\label{monoids}`): states, effects, commutative monoid structure, Remark 3.1
  (`Effect.precomp_one_iff`, `Effect.precomp_mul_of_isCopyable`, `Effect.precompMonoidHom`),
  action of `Effect X` on `X ⟶ Y`, and bilinear compatibility of `copyProd`.
* Section 3.2: Definition 3.2 / `\label{defweaklymarkov}` (`IsWeaklyMarkov`), Definition 3.3
  (`EffectEquiv`), freeness of the effect action (`existsUnique_effect_smul_eq_of_effectEquiv`,
  `stabilizer_effect_eq_bot`), mass, and Proposition 3.4 / `\label{weaklydiscardable}`
  (`normalize`, `existsUnique_isDiscardable_and_effectEquiv`).
* Section 4 (`\label{secindep}`): Definition 4.1 / `\label{defcondind}` (`tensorTuple`,
  `copyProdTuple`, `projTuple`, `marginal`, `ExhibitsCondIndep`, `ExhibitsCondIndep₂`,
  `ExhibitsCondIndep₃`).
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory ComonObj

/-! ### Copyable and discardable morphisms -/

section CopyableDiscardable

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- A morphism `f : X ⟶ Y` in a copy-discard category is copyable (or functional) if copying the
output of `f` agrees with copying the input and applying `f` to both branches. -/
def IsCopyable {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≫ Δ[Y] = Δ[X] ≫ (f ⊗ₘ f)

/-- Unfolding equation for `IsCopyable`. -/
theorem isCopyable_def {X Y : C} (f : X ⟶ Y) :
    IsCopyable f = (f ≫ Δ[Y] = Δ[X] ≫ (f ⊗ₘ f)) :=
  rfl

@[simp, grind =]
theorem isCopyable_iff {X Y : C} (f : X ⟶ Y) :
    IsCopyable f ↔ f ≫ Δ[Y] = Δ[X] ≫ (f ⊗ₘ f) :=
  Iff.rfl

/-- Identity morphisms are copyable. -/
theorem IsCopyable.id (X : C) : IsCopyable (𝟙 X) := by
  simp

/-- Copyable morphisms are closed under composition. -/
theorem IsCopyable.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCopyable f) (hg : IsCopyable g) : IsCopyable (f ≫ g) := by
  rw [isCopyable_iff] at hf hg ⊢
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, tensorHom_comp_tensorHom]

/-- Copyable morphisms are closed under monoidal tensor products of morphisms. -/
theorem IsCopyable.tensorHom {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : IsCopyable f) (hg : IsCopyable g) : IsCopyable (f ⊗ₘ g) := by
  rw [isCopyable_iff] at hf hg ⊢
  rw [CopyDiscardCategory.copy_tensor, CopyDiscardCategory.copy_tensor,
    tensorHom_comp_tensorHom_assoc, hf, hg, ← tensorHom_comp_tensorHom_assoc, tensorμ_natural,
    Category.assoc]

/-- Left whiskering preserves copyable morphisms. -/
theorem IsCopyable.whiskerLeft (X : C) {Y Z : C} {f : Y ⟶ Z} (hf : IsCopyable f) :
    IsCopyable (X ◁ f) := by
  rw [← id_tensorHom]
  exact (IsCopyable.id X).tensorHom hf

/-- Right whiskering preserves copyable morphisms. -/
theorem IsCopyable.whiskerRight {X Y : C} {f : X ⟶ Y} (hf : IsCopyable f) (Z : C) :
    IsCopyable (f ▷ Z) := by
  rw [← tensorHom_id]
  exact hf.tensorHom (IsCopyable.id Z)

/-- Discard morphisms in a copy-discard category are copyable. -/
theorem IsCopyable.discard (X : C) : IsCopyable ε[X] := by
  rw [isCopyable_iff, CopyDiscardCategory.copy_unit]
  simp [unitors_inv_equal]

/-- Every deterministic morphism is copyable. -/
theorem IsCopyable.of_deterministic {X Y : C} (f : X ⟶ Y) [Deterministic f] : IsCopyable f :=
  Deterministic.copy_natural f

/-- A morphism `f : X ⟶ Y` in a copy-discard category is discardable (or full) if discarding its
output equals discarding its input directly. -/
def IsDiscardable {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≫ ε[Y] = ε[X]

/-- Unfolding equation for `IsDiscardable`. -/
theorem isDiscardable_def {X Y : C} (f : X ⟶ Y) :
    IsDiscardable f = (f ≫ ε[Y] = ε[X]) :=
  rfl

@[simp, grind =]
theorem isDiscardable_iff {X Y : C} (f : X ⟶ Y) :
    IsDiscardable f ↔ f ≫ ε[Y] = ε[X] :=
  Iff.rfl

/-- Identity morphisms are discardable. -/
theorem IsDiscardable.id (X : C) : IsDiscardable (𝟙 X) := by
  simp

/-- Discardable morphisms are closed under composition. -/
theorem IsDiscardable.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsDiscardable f) (hg : IsDiscardable g) : IsDiscardable (f ≫ g) := by
  rw [isDiscardable_iff] at hf hg ⊢
  rw [Category.assoc, hg, hf]

/-- If `f ≫ g` and `g` are discardable, then `f` is discardable. -/
theorem IsDiscardable.of_comp_right {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : IsDiscardable (f ≫ g)) (hg : IsDiscardable g) : IsDiscardable f := by
  rw [isDiscardable_iff] at hfg hg ⊢
  rwa [Category.assoc, hg] at hfg

/-- Discardable morphisms are closed under monoidal tensor products of morphisms. -/
theorem IsDiscardable.tensorHom {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : IsDiscardable f) (hg : IsDiscardable g) : IsDiscardable (f ⊗ₘ g) := by
  rw [isDiscardable_iff] at hf hg ⊢
  rw [CopyDiscardCategory.discard_tensor, CopyDiscardCategory.discard_tensor,
    tensorHom_comp_tensorHom_assoc, hf, hg]

/-- Left whiskering preserves discardable morphisms. -/
theorem IsDiscardable.whiskerLeft (X : C) {Y Z : C} {f : Y ⟶ Z} (hf : IsDiscardable f) :
    IsDiscardable (X ◁ f) := by
  rw [← id_tensorHom]
  exact (IsDiscardable.id X).tensorHom hf

/-- Right whiskering preserves discardable morphisms. -/
theorem IsDiscardable.whiskerRight {X Y : C} {f : X ⟶ Y} (hf : IsDiscardable f) (Z : C) :
    IsDiscardable (f ▷ Z) := by
  rw [← tensorHom_id]
  exact hf.tensorHom (IsDiscardable.id Z)

/-- Discard morphisms in a copy-discard category are discardable. -/
theorem IsDiscardable.discard (X : C) : IsDiscardable ε[X] := by
  rw [isDiscardable_iff, CopyDiscardCategory.discard_unit, Category.comp_id]

/-- Copy morphisms in a copy-discard category are discardable. -/
theorem IsDiscardable.copy (X : C) : IsDiscardable Δ[X] := by
  rw [isDiscardable_iff, CopyDiscardCategory.discard_tensor, counit_comul_hom_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Left unitor homomorphisms in a copy-discard category are discardable. -/
theorem IsDiscardable.leftUnitor_hom (X : C) : IsDiscardable (λ_ X).hom := by
  rw [isDiscardable_iff, CopyDiscardCategory.discard_tensor, CopyDiscardCategory.discard_unit,
    id_tensorHom, ← leftUnitor_naturality]

/-- Right unitor homomorphisms in a copy-discard category are discardable. -/
theorem IsDiscardable.rightUnitor_hom (X : C) : IsDiscardable (ρ_ X).hom := by
  rw [isDiscardable_iff, CopyDiscardCategory.discard_tensor, CopyDiscardCategory.discard_unit,
    tensorHom_id, unitors_equal, ← rightUnitor_naturality]

/-- Every deterministic morphism is discardable. -/
theorem IsDiscardable.of_deterministic {X Y : C} (f : X ⟶ Y) [Deterministic f] :
    IsDiscardable f :=
  Deterministic.discard_natural f

/-- A morphism in a copy-discard category is both copyable and discardable if and only if it is
deterministic (a comonoid homomorphism). -/
theorem isCopyable_and_isDiscardable_iff_deterministic {X Y : C} (f : X ⟶ Y) :
    IsCopyable f ∧ IsDiscardable f ↔ Deterministic f :=
  ⟨fun ⟨hc, hd⟩ ↦ { hom_counit := hd, hom_comul := hc },
    fun h ↦ ⟨h.hom_comul, h.hom_counit⟩⟩

end CopyableDiscardable

/-! ### Naturality of copy/discard and Fox's cartesian characterization -/

section FoxCartesian

/-- The diagonal tensor endofunctor sending `X` to `X ⊗ X` and `f` to `f ⊗ₘ f`. -/
def tensorDiagFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : C ⥤ C where
  obj X := X ⊗ X
  map f := f ⊗ₘ f
  map_id X := by simp
  map_comp f g := by simp

@[simp, grind =]
theorem tensorDiagFunctor_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (X : C) :
    (tensorDiagFunctor C).obj X = X ⊗ X :=
  rfl

@[simp, grind =]
theorem tensorDiagFunctor_map {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X Y : C} (f : X ⟶ Y) :
    (tensorDiagFunctor C).map f = f ⊗ₘ f :=
  rfl

section CopyDiscardNaturality

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- The copy maps assemble into a natural transformation `𝟭 C ⟶ tensorDiagFunctor C` if and only
if every morphism in `C` is copyable. -/
theorem copy_natural_iff_forall_isCopyable :
    (∃ τΔ : 𝟭 C ⟶ tensorDiagFunctor C, ∀ X : C, τΔ.app X = Δ[X]) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCopyable f := by
  constructor
  · rintro ⟨τΔ, hτ⟩ X Y f
    have hnat := τΔ.naturality f
    simpa [hτ] using hnat
  · intro h
    exact ⟨{ app := fun X ↦ Δ[X], naturality := fun _ _ f ↦ h f }, fun _ ↦ rfl⟩

/-- The discard maps assemble into a natural transformation `𝟭 C ⟶ (Functor.const C).obj (𝟙_ C)`
if and only if every morphism in `C` is discardable. -/
theorem discard_natural_iff_forall_isDiscardable :
    (∃ τε : 𝟭 C ⟶ (Functor.const C).obj (𝟙_ C), ∀ X : C, τε.app X = ε[X]) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsDiscardable f := by
  constructor
  · rintro ⟨τε, hτ⟩ X Y f
    have hnat := τε.naturality f
    simpa [hτ] using hnat
  · intro h
    refine ⟨{ app := fun X ↦ ε[X], naturality := fun _ _ f ↦ ?_ }, fun _ ↦ rfl⟩
    simpa using h f

/-- In any copy-discard category, copying `X ⊗ Y` and projecting onto the first and second factors
via discarding recovers the identity on `X ⊗ Y`. -/
theorem copy_tensor_comp_fst_snd (X Y : C) :
    @comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) ≫
      (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ ((ε[X] ▷ Y) ≫ (λ_ Y).hom)) = 𝟙 (X ⊗ Y) := by
  have hμ :
      tensorμ X (𝟙_ C) (𝟙_ C) Y ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) =
        (ρ_ X).hom ⊗ₘ (λ_ Y).hom := by
    have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
      simp [← unitors_equal]
    simp [tensorμ, hβ]
  rw [CopyDiscardCategory.copy_tensor X Y, ← tensorHom_comp_tensorHom, ← id_tensorHom,
    ← tensorHom_id, Category.assoc, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    id_tensorHom, tensorHom_id, comul_counit, counit_comul, hμ, tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]

/-- When every morphism in a copy-discard category is copyable and discardable, the underlying
monoidal category carries a canonical `CartesianMonoidalCategory` structure with `𝟙_ C` terminal,
discard-induced projections, and lift `Δ[Z] ≫ (f ⊗ₘ g)`. -/
@[instance_reducible]
def cartesianMonoidalCategoryOfForallIsCopyableAndIsDiscardable
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCopyable f ∧ IsDiscardable f) :
    CartesianMonoidalCategory.{v} C where
  toMonoidalCategory := inferInstance
  isTerminalTensorUnit :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ ε[X]) (by
      intro X u
      calc
        u = u ≫ 𝟙 (𝟙_ C) := (Category.comp_id u).symm
        _ = u ≫ ε[𝟙_ C] := by rw [CopyDiscardCategory.discard_unit]
        _ = ε[X] := (h u).2)
  fst X Y := (X ◁ ε[Y]) ≫ (ρ_ X).hom
  snd X Y := (ε[X] ▷ Y) ≫ (λ_ Y).hom
  fst_def _ _ := by rfl
  snd_def _ _ := by rfl
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.IsLimit.mk _
      (fun {Z} f g ↦ Δ[Z] ≫ (f ⊗ₘ g))
      (by
        intro Z f g
        dsimp
        rw [Category.assoc, ← Category.assoc (f ⊗ₘ g), ← id_tensorHom, tensorHom_comp_tensorHom,
          Category.comp_id, (h g).2, comul_counit_hom_assoc, Iso.inv_hom_id, Category.comp_id])
      (by
        intro Z f g
        dsimp
        rw [Category.assoc, ← Category.assoc (f ⊗ₘ g), ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.comp_id, (h f).2, counit_comul_hom_assoc, Iso.inv_hom_id, Category.comp_id])
      (by
        intro Z f g m hm₁ hm₂
        dsimp at m hm₁ hm₂
        subst hm₁ hm₂
        rw [← tensorHom_comp_tensorHom, ← Category.assoc, ← (h m).1, Category.assoc,
          copy_tensor_comp_fst_snd, Category.comp_id])

end CopyDiscardNaturality

section CartesianUniqueness

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- For any copy-discard structure on a cartesian monoidal category, the discard map `ε[X]` agrees
with the unique terminal morphism `toUnit X`. -/
theorem discard_eq_toUnit_of_cartesian (X : C) :
    ε[X] = CartesianMonoidalCategory.toUnit X :=
  counit_eq_toUnit X

/-- For any copy-discard structure on a cartesian monoidal category, the copy map `Δ[X]` agrees
with the diagonal morphism `lift (𝟙 X) (𝟙 X)`. -/
theorem copy_eq_lift_id_of_cartesian (X : C) :
    Δ[X] = CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) :=
  comul_eq_lift X

/-- Every morphism is copyable with respect to any copy-discard structure on a cartesian monoidal
category. -/
theorem isCopyable_of_cartesian {X Y : C} (f : X ⟶ Y) : IsCopyable f := by
  rw [isCopyable_iff, copy_eq_lift_id_of_cartesian, copy_eq_lift_id_of_cartesian]
  ext <;> simp

/-- Every morphism is discardable with respect to any copy-discard structure on a cartesian
monoidal category. -/
theorem isDiscardable_of_cartesian {X Y : C} (f : X ⟶ Y) : IsDiscardable f := by
  rw [isDiscardable_iff, discard_eq_toUnit_of_cartesian, discard_eq_toUnit_of_cartesian,
    CartesianMonoidalCategory.comp_toUnit]

end CartesianUniqueness

section FoxEquivalences

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- If the ambient monoidal category of a copy-discard category admits a compatible
`CartesianMonoidalCategory` structure, then every morphism is both copyable and discardable. -/
theorem isCopyable_and_isDiscardable_of_cartesianMonoidalCategory
    (cart : CartesianMonoidalCategory.{v} C)
    (hcart : cart.toMonoidalCategory = ‹MonoidalCategory.{v} C›)
    {X Y : C} (f : X ⟶ Y) : IsCopyable f ∧ IsDiscardable f := by
  rcases cart with @⟨@⟨toMon, isTerm, fst, snd, fst_def, snd_def⟩, isProd⟩
  subst hcart
  let toSemi : SemiCartesianMonoidalCategory.{v} C :=
    @SemiCartesianMonoidalCategory.mk C _ ‹MonoidalCategory.{v} C› isTerm fst snd fst_def snd_def
  let cart' : CartesianMonoidalCategory.{v} C :=
    @CartesianMonoidalCategory.mk C _ toSemi isProd
  exact ⟨@isCopyable_of_cartesian C _ cart' _ _ _ f,
    @isDiscardable_of_cartesian C _ cart' _ _ _ f⟩

/-- Fox's theorem (first equivalence): a copy-discard category is cartesian monoidal (with the
same underlying monoidal structure) if and only if every morphism is copyable and discardable. -/
theorem exists_cartesianMonoidalCategory_iff_forall_isCopyable_and_isDiscardable :
    (∃ cart : CartesianMonoidalCategory.{v} C,
        cart.toMonoidalCategory = ‹MonoidalCategory.{v} C›) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCopyable f ∧ IsDiscardable f := by
  constructor
  · rintro ⟨cart, hcart⟩ X Y f
    exact isCopyable_and_isDiscardable_of_cartesianMonoidalCategory cart hcart f
  · intro h
    exact ⟨cartesianMonoidalCategoryOfForallIsCopyableAndIsDiscardable h, rfl⟩

/-- Fox's theorem (second equivalence): every morphism in a copy-discard category is copyable and
discardable if and only if both the copy maps and the discard maps are natural transformations. -/
theorem forall_isCopyable_and_isDiscardable_iff_copy_and_discard_natural :
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCopyable f ∧ IsDiscardable f) ↔
      (∃ τΔ : 𝟭 C ⟶ tensorDiagFunctor C, ∀ X : C, τΔ.app X = Δ[X]) ∧
        (∃ τε : 𝟭 C ⟶ (Functor.const C).obj (𝟙_ C), ∀ X : C, τε.app X = ε[X]) := by
  rw [copy_natural_iff_forall_isCopyable, discard_natural_iff_forall_isDiscardable]
  exact ⟨fun h ↦ ⟨fun _ _ f ↦ (h f).1, fun _ _ f ↦ (h f).2⟩,
    fun ⟨hc, hd⟩ _ _ f ↦ ⟨hc f, hd f⟩⟩

/-- Fox's theorem (third equivalence): a copy-discard category is cartesian monoidal (with the same
underlying monoidal structure) if and only if both the copy maps and the discard maps are natural
transformations. -/
theorem exists_cartesianMonoidalCategory_iff_copy_and_discard_natural :
    (∃ cart : CartesianMonoidalCategory.{v} C,
        cart.toMonoidalCategory = ‹MonoidalCategory.{v} C›) ↔
      (∃ τΔ : 𝟭 C ⟶ tensorDiagFunctor C, ∀ X : C, τΔ.app X = Δ[X]) ∧
        (∃ τε : 𝟭 C ⟶ (Functor.const C).obj (𝟙_ C), ∀ X : C, τε.app X = ε[X]) :=
  exists_cartesianMonoidalCategory_iff_forall_isCopyable_and_isDiscardable.trans
    forall_isCopyable_and_isDiscardable_iff_copy_and_discard_natural

end FoxEquivalences

end FoxCartesian

/-! ### Markov categories -/

section MarkovCategory

section MarkovEquivalences

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- A copy-discard structure on `C` extends to `CategoryTheory.MarkovCategory C` (with the same
underlying `CopyDiscardCategory`) if and only if every morphism is discardable. -/
theorem exists_markovCategory_iff_forall_isDiscardable :
    (∃ m : MarkovCategory C, m.toCopyDiscardCategory = ‹CopyDiscardCategory.{v} C›) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsDiscardable f := by
  constructor
  · rintro ⟨m, hm⟩ X Y f
    rw [isDiscardable_iff]
    have hd := @MarkovCategory.discard_natural C _ _ m X Y f
    rwa [hm] at hd
  · intro h
    exact ⟨{ toCopyDiscardCategory := ‹CopyDiscardCategory.{v} C›
             discard_natural := fun f ↦ (isDiscardable_iff f).mp (h f) }, rfl⟩

/-- A copy-discard structure on `C` extends to `CategoryTheory.MarkovCategory C` if and only if its
monoidal unit `𝟙_ C` is terminal. -/
theorem exists_markovCategory_iff_isTerminal_unit :
    (∃ m : MarkovCategory C, m.toCopyDiscardCategory = ‹CopyDiscardCategory.{v} C›) ↔
      Nonempty (Limits.IsTerminal (𝟙_ C)) := by
  rw [exists_markovCategory_iff_forall_isDiscardable]
  constructor
  · intro h
    refine ⟨Limits.IsTerminal.ofUniqueHom (fun X ↦ ε[X]) fun X u ↦ ?_⟩
    calc
      u = u ≫ 𝟙 (𝟙_ C) := (Category.comp_id u).symm
      _ = u ≫ ε[𝟙_ C] := by rw [CopyDiscardCategory.discard_unit]
      _ = ε[X] := (isDiscardable_iff u).mp (h u)
  · rintro ⟨hT⟩ X Y f
    exact (isDiscardable_iff f).mpr (hT.hom_ext (f ≫ ε[Y]) ε[X])

/-- A copy-discard structure on `C` extends to `CategoryTheory.MarkovCategory C` if and only if the
discard maps form a natural transformation to the constant functor at `𝟙_ C`. -/
theorem exists_markovCategory_iff_discard_natural :
    (∃ m : MarkovCategory C, m.toCopyDiscardCategory = ‹CopyDiscardCategory.{v} C›) ↔
      ∃ τε : 𝟭 C ⟶ (Functor.const C).obj (𝟙_ C), ∀ X : C, τε.app X = ε[X] := by
  rw [exists_markovCategory_iff_forall_isDiscardable, discard_natural_iff_forall_isDiscardable]

/-- In a copy-discard category, the monoidal unit `𝟙_ C` is terminal if and only if the discard
maps form a natural transformation to the constant functor at `𝟙_ C`. -/
theorem nonempty_isTerminal_unit_iff_discard_natural :
    Nonempty (Limits.IsTerminal (𝟙_ C)) ↔
      ∃ τε : 𝟭 C ⟶ (Functor.const C).obj (𝟙_ C), ∀ X : C, τε.app X = ε[X] :=
  (exists_markovCategory_iff_isTerminal_unit C).symm.trans
    (exists_markovCategory_iff_discard_natural C)

end MarkovEquivalences

/-- Any copy-discard structure on a cartesian monoidal category extends canonically to a
`MarkovCategory`. -/
@[instance_reducible]
def markovCategoryOfCartesian {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] : MarkovCategory C where
  toCopyDiscardCategory := ‹CopyDiscardCategory.{v} C›
  discard_natural f := (isDiscardable_iff f).mp (isDiscardable_of_cartesian f)

end MarkovCategory

/-! ### States, the commutative monoid of effects, scaling action, and copy-products -/

section EffectsAndAction

/-- A state on an object `X` in a monoidal category is a morphism `𝟙_ C ⟶ X` from the monoidal
unit. -/
abbrev State (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] (X : C) : Type v :=
  𝟙_ C ⟶ X

/-- An effect on an object `X` in a monoidal category is a morphism `X ⟶ 𝟙_ C` into the monoidal
unit, bundled as a one-field structure so that `Effect X` carries its canonical commutative monoid
(and group) structure cleanly. -/
@[ext]
structure Effect {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (X : C) : Type v where
  /-- The underlying morphism `X ⟶ 𝟙_ C` of an effect. -/
  hom : X ⟶ 𝟙_ C

/-- Precomposition of an effect `a : Effect Y` along a morphism `f : X ⟶ Y`. -/
def Effect.precomp {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X Y : C} (f : X ⟶ Y) (a : Effect Y) : Effect X :=
  ⟨f ≫ a.hom⟩

@[simp, grind =]
theorem Effect.precomp_hom {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X Y : C} (f : X ⟶ Y) (a : Effect Y) :
    (Effect.precomp f a).hom = f ≫ a.hom :=
  rfl

@[simp, grind =]
theorem Effect.precomp_id {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X : C} (a : Effect X) :
    Effect.precomp (𝟙 X) a = a := by
  ext
  simp

@[simp, grind =]
theorem Effect.precomp_comp {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Effect Z) :
    Effect.precomp (f ≫ g) a = Effect.precomp f (Effect.precomp g a) := by
  ext
  simp

private theorem comp_tensorHom_left {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X₁ X₂ X₃ Y₁ Y₂ : C} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (f : Y₁ ⟶ Y₂) :
    (u ≫ v) ⊗ₘ f = (u ▷ Y₁) ≫ (v ⊗ₘ f) := by
  conv_lhs => rw [← Category.id_comp f]
  rw [← tensorHom_comp_tensorHom, tensorHom_id]

private theorem comp_tensorHom_right {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X₁ X₂ X₃ Y₁ Y₂ : C} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (f : Y₁ ⟶ Y₂) :
    (u ≫ v) ⊗ₘ f = (u ⊗ₘ f) ≫ (v ▷ Y₂) := by
  conv_lhs => rw [← Category.comp_id f]
  rw [← tensorHom_comp_tensorHom, tensorHom_id]

private theorem tensorHom_comp_left {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X₁ X₂ Y₁ Y₂ Y₃ : C} (f : X₁ ⟶ X₂) (u : Y₁ ⟶ Y₂) (v : Y₂ ⟶ Y₃) :
    f ⊗ₘ (u ≫ v) = (X₁ ◁ u) ≫ (f ⊗ₘ v) := by
  conv_lhs => rw [← Category.id_comp f]
  rw [← tensorHom_comp_tensorHom, id_tensorHom]

private theorem tensorHom_comp_right {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X₁ X₂ Y₁ Y₂ Y₃ : C} (f : X₁ ⟶ X₂) (u : Y₁ ⟶ Y₂) (v : Y₂ ⟶ Y₃) :
    f ⊗ₘ (u ≫ v) = (f ⊗ₘ u) ≫ (X₂ ◁ v) := by
  conv_lhs => rw [← Category.comp_id f]
  rw [← tensorHom_comp_tensorHom, id_tensorHom]

section CopyDiscardEffects

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- The unit effect on `X` is the discard morphism `ε[X]`. -/
instance instOneEffect (X : C) : One (Effect X) where
  one := ⟨ε[X]⟩

@[simp, grind =]
theorem Effect.one_hom (X : C) : (1 : Effect X).hom = ε[X] :=
  rfl

/-- Multiplication of effects on `X` copies `X`, evaluates both effects, and multiplies in
`𝟙_ C`. -/
instance instMulEffect (X : C) : Mul (Effect X) where
  mul a b := ⟨Δ[X] ≫ (a.hom ⊗ₘ b.hom) ≫ (λ_ (𝟙_ C)).hom⟩

@[simp, grind =]
theorem Effect.mul_hom {X : C} (a b : Effect X) :
    (a * b).hom = Δ[X] ≫ (a.hom ⊗ₘ b.hom) ≫ (λ_ (𝟙_ C)).hom :=
  rfl

/-- In a copy-discard category, effects on `X` form a commutative monoid with unit `ε[X]` and
multiplication given by copying `X` and multiplying in `𝟙_ C`. -/
instance instCommMonoidEffect (X : C) : CommMonoid (Effect X) where
  one_mul a := by
    ext
    rw [Effect.mul_hom, Effect.one_hom, counit_comul_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  mul_one a := by
    ext
    rw [Effect.mul_hom, Effect.one_hom, comul_counit_hom_assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]
  mul_assoc a b c := by
    ext
    simp only [Effect.mul_hom]
    have htri :
        (λ_ (𝟙_ C)).hom ▷ 𝟙_ C =
          (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
      rw [MonoidalCategory.triangle, unitors_equal]
    rw [comp_tensorHom_left, comp_tensorHom_right, tensorHom_comp_left, tensorHom_comp_right]
    simp only [Category.assoc]
    rw [reassoc_of% htri, associator_naturality_assoc, ← comul_assoc_assoc]
  mul_comm a b := by
    ext
    simp only [Effect.mul_hom]
    conv_lhs => rw [← IsCommComonObj.comul_comm X]
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor,
      unitors_equal]

/-- Multiplication of effects expressed using the right unitor of `𝟙_ C`. -/
theorem Effect.mul_hom_rightUnitor {X : C} (a b : Effect X) :
    (a * b).hom = Δ[X] ≫ (a.hom ⊗ₘ b.hom) ≫ (ρ_ (𝟙_ C)).hom := by
  rw [Effect.mul_hom, unitors_equal]

/-- The commutative monoid `Effect X` is multiplicatively isomorphic to Mathlib's convolution
monoid `Conv X (𝟙_ C)`. -/
def effectConvMulEquiv (X : C) : Effect X ≃* Conv X (𝟙_ C) where
  toFun a := a.hom
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    change Δ[X] ≫ (a.hom ⊗ₘ b.hom) ≫ (λ_ (𝟙_ C)).hom =
      Δ[X] ≫ a.hom ▷ X ≫ 𝟙_ C ◁ b.hom ≫ (λ_ (𝟙_ C)).hom
    simp [tensorHom_def]

@[simp, grind =]
theorem effectConvMulEquiv_apply {X : C} (a : Effect X) :
    effectConvMulEquiv X a = a.hom :=
  rfl

@[simp, grind =]
theorem effectConvMulEquiv_symm_apply {X : C} (f : Conv X (𝟙_ C)) :
    (effectConvMulEquiv X).symm f = ⟨f⟩ :=
  rfl

/-- Precomposing the unit effect along `f : X ⟶ Y` yields the unit effect on `X` if and only if `f`
is discardable. -/
theorem Effect.precomp_one_iff {X Y : C} (f : X ⟶ Y) :
    Effect.precomp f 1 = 1 ↔ IsDiscardable f := by
  simp [Effect.ext_iff]

/-- Precomposition along a copyable morphism preserves products of effects. -/
theorem Effect.precomp_mul_of_isCopyable {X Y : C} {f : X ⟶ Y} (hf : IsCopyable f)
    (a b : Effect Y) :
    Effect.precomp f (a * b) = Effect.precomp f a * Effect.precomp f b := by
  ext
  simp only [Effect.precomp_hom, Effect.mul_hom]
  rw [isCopyable_iff] at hf
  rw [reassoc_of% hf, tensorHom_comp_tensorHom_assoc]

/-- When `f : X ⟶ Y` is both copyable and discardable, precomposition of effects along `f` defines
a monoid homomorphism `Effect Y →* Effect X`. -/
def Effect.precompMonoidHom {X Y : C} (f : X ⟶ Y) (hc : IsCopyable f) (hd : IsDiscardable f) :
    Effect Y →* Effect X where
  toFun := Effect.precomp f
  map_one' := by exact (Effect.precomp_one_iff f).mpr hd
  map_mul' a b := by exact Effect.precomp_mul_of_isCopyable hc a b

@[simp, grind =]
theorem Effect.precompMonoidHom_apply {X Y : C} (f : X ⟶ Y) (hc : IsCopyable f)
    (hd : IsDiscardable f) (a : Effect Y) :
    Effect.precompMonoidHom f hc hd a = Effect.precomp f a :=
  rfl

/-- Scalar action of an effect `a : Effect X` on a morphism `f : X ⟶ Y`, defined by copying `X`,
evaluating `a` on the left branch and `f` on the right branch, and applying `(λ_ Y).hom`. -/
instance instSMulEffectHom (X Y : C) : SMul (Effect X) (X ⟶ Y) where
  smul a f := Δ[X] ≫ (a.hom ⊗ₘ f) ≫ (λ_ Y).hom

/-- Unfolding equation for the scalar action of `Effect X` on `X ⟶ Y`. -/
theorem Effect.smul_def {X Y : C} (a : Effect X) (f : X ⟶ Y) :
    a • f = Δ[X] ≫ (a.hom ⊗ₘ f) ≫ (λ_ Y).hom :=
  rfl

/-- By cocommutativity of copying, the scalar action of `Effect X` on `X ⟶ Y` can equivalently be
written with the effect on the right factor and `(ρ_ Y).hom`. -/
theorem Effect.smul_eq_right {X Y : C} (a : Effect X) (f : X ⟶ Y) :
    a • f = Δ[X] ≫ (f ⊗ₘ a.hom) ≫ (ρ_ Y).hom := by
  rw [Effect.smul_def]
  conv_lhs => rw [← IsCommComonObj.comul_comm X]
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor]

/-- The commutative monoid `Effect X` acts on every hom-set `X ⟶ Y`. -/
instance instMulActionEffectHom (X Y : C) : MulAction (Effect X) (X ⟶ Y) where
  one_smul f := by
    rw [Effect.smul_def, Effect.one_hom, counit_comul_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  mul_smul a b f := by
    simp only [Effect.smul_def, Effect.mul_hom]
    have htri : (λ_ (𝟙_ C)).hom ▷ Y = (α_ (𝟙_ C) (𝟙_ C) Y).hom ≫ (𝟙_ C ◁ (λ_ Y).hom) := by
      rw [MonoidalCategory.triangle, unitors_equal]
    rw [comp_tensorHom_left, comp_tensorHom_right, tensorHom_comp_left, tensorHom_comp_right]
    simp only [Category.assoc]
    rw [reassoc_of% htri, associator_naturality_assoc, ← comul_assoc_assoc]

@[simp]
theorem Effect.mk_smul_hom {X : C} (a b : Effect X) :
    (⟨a • b.hom⟩ : Effect X) = a * b :=
  rfl

/-- Scaling a morphism `f : X ⟶ Y` by an effect `a : Effect X` commutes with arbitrary
postcomposition `g : Y ⟶ Z`. -/
@[simp, reassoc, grind =]
theorem Effect.smul_comp {X Y Z : C} (a : Effect X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a • f) ≫ g = a • (f ≫ g) := by
  rw [Effect.smul_def, Effect.smul_def, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- Precomposing a scaled morphism `a • f` with a copyable morphism `h : W ⟶ X` scales `h ≫ f` by
`Effect.precomp h a`. -/
theorem Effect.comp_smul_of_isCopyable {W X Y : C} {h : W ⟶ X} (hh : IsCopyable h)
    (a : Effect X) (f : X ⟶ Y) :
    h ≫ (a • f) = Effect.precomp h a • (h ≫ f) := by
  rw [isCopyable_iff] at hh
  rw [Effect.smul_def, Effect.smul_def, Effect.precomp_hom, ← Category.assoc, hh, Category.assoc,
    tensorHom_comp_tensorHom_assoc]

/-- The copy-product of two morphisms `f : X ⟶ Y` and `g : X ⟶ Z` with common domain, defined by
copying `X` and applying `f ⊗ₘ g`. -/
def copyProd {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ⊗ Z :=
  Δ[X] ≫ (f ⊗ₘ g)

/-- Unfolding equation for `copyProd`. -/
theorem copyProd_def {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    copyProd f g = Δ[X] ≫ (f ⊗ₘ g) :=
  rfl

@[simp, grind =]
theorem copyProd_smul_left {X Y Z : C} (a : Effect X) (f : X ⟶ Y) (g : X ⟶ Z) :
    copyProd (a • f) g = a • copyProd f g := by
  simp only [copyProd_def, Effect.smul_def]
  rw [comp_tensorHom_left, comp_tensorHom_right, tensorHom_comp_left]
  simp only [Category.assoc, leftUnitor_tensor_hom]
  rw [comul_assoc_assoc, ← associator_naturality_assoc, Iso.hom_inv_id_assoc]

@[simp, grind =]
theorem copyProd_smul_right {X Y Z : C} (a : Effect X) (f : X ⟶ Y) (g : X ⟶ Z) :
    copyProd f (a • g) = a • copyProd f g := by
  rw [Effect.smul_eq_right a g, Effect.smul_eq_right a (copyProd f g)]
  simp only [copyProd_def]
  rw [tensorHom_comp_left, tensorHom_comp_right, comp_tensorHom_left]
  simp only [Category.assoc, comul_assoc_assoc, associator_naturality_assoc,
    rightUnitor_tensor_hom]

/-- Postcomposing a copy-product with a tensor product of morphisms distributes componentwise. -/
@[reassoc]
theorem copyProd_comp_tensorHom {X Y₁ Y₂ Z₁ Z₂ : C} (f : X ⟶ Y₁) (g : X ⟶ Z₁)
    (h₁ : Y₁ ⟶ Y₂) (h₂ : Z₁ ⟶ Z₂) :
    copyProd f g ≫ (h₁ ⊗ₘ h₂) = copyProd (f ≫ h₁) (g ≫ h₂) := by
  rw [copyProd_def, copyProd_def, Category.assoc, tensorHom_comp_tensorHom]

/-- Associativity of `copyProd` up to the monoidal associator. -/
@[reassoc]
theorem copyProd_assoc {A X Y Z : C} (f : A ⟶ X) (g : A ⟶ Y) (h : A ⟶ Z) :
    copyProd (copyProd f g) h ≫ (α_ X Y Z).hom = copyProd f (copyProd g h) := by
  simp only [copyProd_def]
  rw [comp_tensorHom_left, tensorHom_comp_left]
  simp only [Category.assoc, associator_naturality, ← comul_assoc_assoc]

/-- Commutativity of `copyProd` up to the symmetric braiding. -/
@[reassoc]
theorem copyProd_comm {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    copyProd f g ≫ (β_ X Y).hom = copyProd g f := by
  rw [copyProd_def, copyProd_def, Category.assoc, BraidedCategory.braiding_naturality,
    ← Category.assoc, IsCommComonObj.comul_comm]

/-- The copy-product of two discardable morphisms is discardable. -/
theorem IsDiscardable.copyProd {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : IsDiscardable f) (hg : IsDiscardable g) : IsDiscardable (copyProd f g) :=
  (IsDiscardable.copy X).comp (hf.tensorHom hg)

end CopyDiscardEffects

end EffectsAndAction

/-! ### Weakly Markov categories, effect equivalence, mass, freeness, and normalization -/

section WeaklyMarkov

/-- A copy-discard category is weakly Markov if every effect `a : Effect X` is invertible in the
commutative monoid `Effect X` for every object `X`. -/
class IsWeaklyMarkov (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] : Prop where
  /-- Every effect on every object has a multiplicative inverse. -/
  isUnit_effect : ∀ {X : C} (a : Effect X), IsUnit a

section WeaklyMarkovTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- Unfolding characterization of `IsWeaklyMarkov` in terms of `IsUnit` on `Effect X`. -/
theorem isWeaklyMarkov_iff_forall_isUnit :
    IsWeaklyMarkov C ↔ ∀ (X : C) (a : Effect X), IsUnit a :=
  ⟨fun h _ a ↦ h.isUnit_effect a, fun h ↦ ⟨fun a ↦ h _ a⟩⟩

/-- In a weakly Markov category, `Effect X` is a commutative group whose underlying `CommMonoid`
is definitionally `instCommMonoidEffect X`. -/
noncomputable scoped instance instCommGroupEffect [IsWeaklyMarkov C] (X : C) :
    CommGroup (Effect X) where
  __ := instCommMonoidEffect X
  inv a := ((IsWeaklyMarkov.isUnit_effect a).unit⁻¹ : (Effect X)ˣ).val
  inv_mul_cancel a := by exact (IsWeaklyMarkov.isUnit_effect a).unit.inv_val

/-- The underlying `CommMonoid` of `instCommGroupEffect X` is definitionally
`instCommMonoidEffect X`. -/
theorem instCommGroupEffect_toCommMonoid [IsWeaklyMarkov C] (X : C) :
    (instCommGroupEffect X).toCommMonoid = instCommMonoidEffect X :=
  rfl

/-- A copy-discard category is weakly Markov if and only if for every object `X`, the monoid
structure `instCommMonoidEffect X` on `Effect X` extends to a `Group` structure. -/
theorem isWeaklyMarkov_iff_exists_group :
    IsWeaklyMarkov C ↔
      ∀ X : C, ∃ g : Group (Effect X), g.toMonoid = (instCommMonoidEffect X).toMonoid := by
  constructor
  · intro _ X
    exact ⟨(instCommGroupEffect X).toGroup, rfl⟩
  · intro h
    refine ⟨fun {X} a ↦ ?_⟩
    obtain ⟨g, hg⟩ := h X
    rcases g with @⟨@⟨toMon, inv, div, div_eq, zpow, zpow_zero, zpow_succ, zpow_neg⟩, inv_mul⟩
    change toMon = (instCommMonoidEffect X).toMonoid at hg
    subst hg
    have hba : inv.inv a * a = 1 := inv_mul a
    exact ⟨⟨a, inv.inv a, mul_comm (inv.inv a) a ▸ hba, hba⟩, rfl⟩

/-- Two parallel morphisms `f, g : X ⟶ Y` are effect-equivalent if they lie in the same orbit
under the scaling action of `Effect X`. -/
def EffectEquiv {X Y : C} (f g : X ⟶ Y) : Prop :=
  ∃ a : Effect X, a • f = g

/-- Unfolding equation for `EffectEquiv`. -/
theorem effectEquiv_def {X Y : C} (f g : X ⟶ Y) :
    EffectEquiv f g = (∃ a : Effect X, a • f = g) :=
  rfl

/-- Effect equivalence is reflexive in any copy-discard category. -/
@[refl]
theorem EffectEquiv.refl {X Y : C} (f : X ⟶ Y) : EffectEquiv f f :=
  ⟨1, one_smul _ f⟩

/-- Scaling `f` by an effect `a` produces a morphism effect-equivalent to `f`. -/
theorem EffectEquiv.smul_left {X Y : C} (a : Effect X) (f : X ⟶ Y) :
    EffectEquiv f (a • f) :=
  ⟨a, rfl⟩

/-- Effect equivalence is transitive in any copy-discard category. -/
theorem EffectEquiv.trans {X Y : C} {f g h : X ⟶ Y}
    (hfg : EffectEquiv f g) (hgh : EffectEquiv g h) : EffectEquiv f h := by
  obtain ⟨a, rfl⟩ := hfg
  obtain ⟨b, rfl⟩ := hgh
  exact ⟨b * a, mul_smul b a f⟩

/-- Effect equivalence is symmetric in a weakly Markov category. -/
@[symm]
theorem EffectEquiv.symm [IsWeaklyMarkov C] {X Y : C} {f g : X ⟶ Y}
    (hfg : EffectEquiv f g) : EffectEquiv g f := by
  obtain ⟨a, rfl⟩ := hfg
  exact ⟨a⁻¹, inv_smul_smul a f⟩

/-- In a weakly Markov category, `EffectEquiv` forms a `Setoid` on every hom-set `X ⟶ Y`. -/
def effectEquivSetoid [IsWeaklyMarkov C] (X Y : C) : Setoid (X ⟶ Y) where
  r := EffectEquiv
  iseqv := ⟨EffectEquiv.refl, EffectEquiv.symm, EffectEquiv.trans⟩

/-- Effect equivalence is preserved by arbitrary postcomposition. -/
theorem EffectEquiv.comp_right {X Y Z : C} {f g : X ⟶ Y} (hfg : EffectEquiv f g) (k : Y ⟶ Z) :
    EffectEquiv (f ≫ k) (g ≫ k) := by
  obtain ⟨a, rfl⟩ := hfg
  exact ⟨a, (Effect.smul_comp a f k).symm⟩

/-- Effect equivalence is compatible with `copyProd` in both arguments. -/
theorem EffectEquiv.copyProd {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : X ⟶ Z}
    (hf : EffectEquiv f₁ f₂) (hg : EffectEquiv g₁ g₂) :
    EffectEquiv (copyProd f₁ g₁) (copyProd f₂ g₂) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  refine ⟨a * b, ?_⟩
  rw [mul_smul, ← copyProd_smul_right, ← copyProd_smul_left]

/-- The mass of a morphism `f : X ⟶ Y` in a copy-discard category is the effect `f ≫ ε[Y]` on `X`
obtained by discarding its output. -/
def mass {X Y : C} (f : X ⟶ Y) : Effect X :=
  ⟨f ≫ ε[Y]⟩

/-- Unfolding equation for `mass`. -/
theorem mass_def {X Y : C} (f : X ⟶ Y) : mass f = ⟨f ≫ ε[Y]⟩ :=
  rfl

@[simp, grind =]
theorem mass_hom {X Y : C} (f : X ⟶ Y) : (mass f).hom = f ≫ ε[Y] :=
  rfl

/-- A morphism is discardable if and only if its mass equals `1` in `Effect X`. -/
@[grind =]
theorem isDiscardable_iff_mass_eq_one {X Y : C} (f : X ⟶ Y) :
    IsDiscardable f ↔ mass f = 1 := by
  simp [Effect.ext_iff]

@[simp, grind =]
theorem mass_eq_one_iff {X Y : C} (f : X ⟶ Y) :
    mass f = 1 ↔ f ≫ ε[Y] = ε[X] := by
  simp [Effect.ext_iff]

@[simp, grind =]
theorem mass_id (X : C) : mass (𝟙 X) = 1 := by
  ext
  simp

@[simp, grind =]
theorem mass_discard (X : C) : mass ε[X] = 1 := by
  ext
  simp [CopyDiscardCategory.discard_unit]

/-- Postcomposing with a discardable morphism preserves mass. -/
theorem mass_comp_of_isDiscardable {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : IsDiscardable g) :
    mass (f ≫ g) = mass f := by
  ext
  rw [isDiscardable_iff] at hg
  simp [hg]

@[simp, grind =]
theorem mass_smul {X Y : C} (a : Effect X) (f : X ⟶ Y) :
    mass (a • f) = a * mass f := by
  ext
  rw [mass_hom, Effect.smul_comp]
  rfl

@[simp, grind =]
theorem mass_copyProd {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    mass (copyProd f g) = mass f * mass g := by
  ext
  simp [copyProd_def, CopyDiscardCategory.discard_tensor, tensorHom_comp_tensorHom_assoc]

/-- In a weakly Markov category, if `a • f = g`, then `a` is uniquely determined as
`(mass f)⁻¹ * mass g`. -/
theorem eq_inv_mass_mul_mass_of_smul_eq [IsWeaklyMarkov C] {X Y : C} {a : Effect X}
    {f g : X ⟶ Y} (h : a • f = g) : a = (mass f)⁻¹ * mass g := by
  have hm : a * mass f = mass g := by rw [← mass_smul, h]
  calc
    a = a * mass f * (mass f)⁻¹ := by simp
    _ = mass g * (mass f)⁻¹ := by rw [hm]
    _ = (mass f)⁻¹ * mass g := mul_comm _ _

/-- In a weakly Markov category, whenever `f` and `g` are effect-equivalent, there exists a unique
effect `a : Effect X` such that `a • f = g`. -/
theorem existsUnique_effect_smul_eq_of_effectEquiv [IsWeaklyMarkov C] {X Y : C} {f g : X ⟶ Y}
    (h : EffectEquiv f g) : ∃! a : Effect X, a • f = g := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  rw [eq_inv_mass_mul_mass_of_smul_eq hb, eq_inv_mass_mul_mass_of_smul_eq ha]

/-- In a weakly Markov category, the scaling action of `Effect X` on every morphism `f : X ⟶ Y` is
injective (free). -/
theorem smul_effect_injective [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    Function.Injective (fun a : Effect X ↦ a • f) := by
  intro a b h
  exact (eq_inv_mass_mul_mass_of_smul_eq h).trans
    (eq_inv_mass_mul_mass_of_smul_eq (rfl : b • f = b • f)).symm

@[simp]
theorem effect_smul_eq_self_iff [IsWeaklyMarkov C] {X Y : C} (a : Effect X) (f : X ⟶ Y) :
    a • f = f ↔ a = 1 :=
  ⟨fun h ↦ smul_effect_injective f (by simpa using h), fun h ↦ by simp [h]⟩

/-- The action of `Effect X` on `X ⟶ Y` in a weakly Markov category has trivial stabilizers. -/
@[simp]
theorem stabilizer_effect_eq_bot [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    MulAction.stabilizer (Effect X) f = ⊥ := by
  ext a
  simp

/-- The normalization of a morphism `f : X ⟶ Y` in a weakly Markov category, defined by rescaling
`f` by the inverse of its mass. -/
noncomputable def normalize [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  (mass f)⁻¹ • f

/-- Unfolding equation for `normalize`. -/
theorem normalize_def [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    normalize f = (mass f)⁻¹ • f :=
  rfl

@[simp, grind =]
theorem mass_normalize [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    mass (normalize f) = 1 := by
  rw [normalize_def, mass_smul, inv_mul_cancel]

/-- The normalization of any morphism in a weakly Markov category is discardable. -/
theorem isDiscardable_normalize [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    IsDiscardable (normalize f) := by
  rw [isDiscardable_iff_mass_eq_one, mass_normalize]

/-- Every morphism in a weakly Markov category is effect-equivalent to its normalization. -/
theorem effectEquiv_normalize [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    EffectEquiv f (normalize f) :=
  ⟨(mass f)⁻¹, rfl⟩

@[simp, grind =]
theorem mass_smul_normalize [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    mass f • normalize f = f := by
  rw [normalize_def, smul_inv_smul]

/-- Any discardable morphism effect-equivalent to `f` must equal `normalize f`. -/
theorem eq_normalize_of_isDiscardable_of_effectEquiv [IsWeaklyMarkov C] {X Y : C} {f d : X ⟶ Y}
    (hd : IsDiscardable d) (heq : EffectEquiv f d) : d = normalize f := by
  obtain ⟨a, rfl⟩ := heq
  rw [isDiscardable_iff_mass_eq_one, mass_smul] at hd
  have ha : a = (mass f)⁻¹ := mul_eq_one_iff_eq_inv.mp (mul_comm a (mass f) ▸ hd)
  rw [ha, normalize_def]

/-- Every morphism `f : X ⟶ Y` in a weakly Markov category is effect-equivalent to a unique
discardable morphism, namely `normalize f`. -/
theorem existsUnique_isDiscardable_and_effectEquiv [IsWeaklyMarkov C] {X Y : C} (f : X ⟶ Y) :
    ∃! d : X ⟶ Y, IsDiscardable d ∧ EffectEquiv f d :=
  ⟨normalize f, ⟨isDiscardable_normalize f, effectEquiv_normalize f⟩,
    fun _ ⟨hd, heq⟩ ↦ eq_normalize_of_isDiscardable_of_effectEquiv hd heq⟩

@[simp, grind =]
theorem normalize_smul [IsWeaklyMarkov C] {X Y : C} (a : Effect X) (f : X ⟶ Y) :
    normalize (a • f) = normalize f := by
  apply eq_normalize_of_isDiscardable_of_effectEquiv (isDiscardable_normalize (a • f))
  exact (EffectEquiv.smul_left a f).trans (effectEquiv_normalize (a • f))

/-- Normalizing an already discardable morphism leaves it unchanged. -/
theorem normalize_eq_self_of_isDiscardable [IsWeaklyMarkov C] {X Y : C} {f : X ⟶ Y}
    (hf : IsDiscardable f) : normalize f = f :=
  (eq_normalize_of_isDiscardable_of_effectEquiv hf (EffectEquiv.refl f)).symm

/-- Two morphisms in a weakly Markov category are effect-equivalent if and only if their
normalizations coincide. -/
theorem effectEquiv_iff_normalize_eq [IsWeaklyMarkov C] {X Y : C} (f g : X ⟶ Y) :
    EffectEquiv f g ↔ normalize f = normalize g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (normalize_smul a f).symm
  · intro h
    exact (effectEquiv_normalize f).trans (h ▸ (effectEquiv_normalize g).symm)

end WeaklyMarkovTheory

section MarkovWeaklyMarkov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- In a Markov category, there is a unique effect `ε[X]` on every object `X`. -/
instance instUniqueEffectOfMarkovCategory (X : C) : Unique (Effect X) where
  default := 1
  uniq a := Effect.ext (MarkovCategory.eq_discard X a.hom)

/-- Every Markov category is weakly Markov, with `Effect X` the trivial group on every object. -/
instance instIsWeaklyMarkovOfMarkovCategory : IsWeaklyMarkov C where
  isUnit_effect a := by
    rw [Subsingleton.elim a 1]
    exact isUnit_one

/-- In a Markov category, two parallel morphisms are effect-equivalent if and only if they are
equal. -/
theorem effectEquiv_iff_eq_of_markovCategory {X Y : C} (f g : X ⟶ Y) :
    EffectEquiv f g ↔ f = g := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subsingleton.elim a 1, one_smul]
  · rintro rfl
    exact EffectEquiv.refl f

end MarkovWeaklyMarkov

end WeaklyMarkov

/-! ### Tuples, marginals, and conditional independence -/

section ConditionalIndependence

/-- Right-associated `n`-ary monoidal product of a tuple `X : Fin n → C`, defined so that `n = 0`
gives `𝟙_ C`, `n = 1` gives `X 0`, `n = 2` gives `X 0 ⊗ X 1`, and `n = 3` gives
`X 0 ⊗ (X 1 ⊗ X 2)` definitionally. -/
@[reducible]
def tensorTuple {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] :
    {n : ℕ} → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | 1, X => X 0
  | _ + 2, X => X 0 ⊗ tensorTuple (fun j ↦ X j.succ)

/-- Recursive unfolding of `tensorTuple` on `(n + 2)`-tuples in terms of `Fin.tail`. -/
theorem tensorTuple_succ_succ {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {n : ℕ} (X : Fin (n + 2) → C) :
    tensorTuple X = X 0 ⊗ tensorTuple (Fin.tail X) :=
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- Right-associated `n`-ary copy-product of a family `g : (i : Fin n) → (A ⟶ X i)` of morphisms
sharing a common domain `A`. -/
def copyProdTuple {A : C} :
    {n : ℕ} → {X : Fin n → C} → ((i : Fin n) → (A ⟶ X i)) → (A ⟶ tensorTuple X)
  | 0, _, _ => ε[A]
  | 1, _, g => g 0
  | _ + 2, _, g => copyProd (g 0) (copyProdTuple (fun j ↦ g j.succ))

/-- Recursive unfolding of `copyProdTuple` on `(n + 2)`-tuples in terms of `Fin.tail`. -/
theorem copyProdTuple_succ_succ {n : ℕ} {A : C} {X : Fin (n + 2) → C}
    (g : (i : Fin (n + 2)) → (A ⟶ X i)) :
    copyProdTuple g = copyProd (g 0) (copyProdTuple (Fin.tail g)) :=
  rfl

/-- Canonical `i`-th marginal projection `tensorTuple X ⟶ X i` obtained by discarding all factors
`X j` for `j ≠ i`. -/
def projTuple : {n : ℕ} → (X : Fin n → C) → (i : Fin n) → (tensorTuple X ⟶ X i)
  | 0, _, i => i.elim0
  | 1, X, i => eqToHom (congrArg X (Subsingleton.elim 0 i))
  | _ + 2, X, i =>
      Fin.cases ((X 0 ◁ ε[tensorTuple (fun j ↦ X j.succ)]) ≫ (ρ_ (X 0)).hom)
        (fun j ↦ (ε[X 0] ▷ tensorTuple (fun k ↦ X k.succ)) ≫
          (λ_ (tensorTuple (fun k ↦ X k.succ))).hom ≫ projTuple (fun k ↦ X k.succ) j) i

/-- Every marginal projection `projTuple X i` is discardable. -/
theorem isDiscardable_projTuple :
    ∀ {n : ℕ} (X : Fin n → C) (i : Fin n), IsDiscardable (projTuple X i)
  | 0, _, i => i.elim0
  | 1, X, i => by
      cases Subsingleton.elim i 0
      exact IsDiscardable.id (X 0)
  | _ + 2, X, i =>
      Fin.cases
        (((IsDiscardable.discard _).whiskerLeft (X 0)).comp
          (IsDiscardable.rightUnitor_hom _))
        (fun j ↦ ((IsDiscardable.discard _).whiskerRight _).comp
          ((IsDiscardable.leftUnitor_hom _).comp (isDiscardable_projTuple (fun k ↦ X k.succ) j))) i

/-- The `n`-ary copy-product of discardable morphisms is discardable. -/
theorem isDiscardable_copyProdTuple {A : C} :
    ∀ {n : ℕ} {X : Fin n → C} {g : (i : Fin n) → (A ⟶ X i)},
      (∀ i : Fin n, IsDiscardable (g i)) → IsDiscardable (copyProdTuple g)
  | 0, _, _, _ => IsDiscardable.discard A
  | 1, _, _, hg => hg 0
  | _ + 2, _, _, hg =>
      (hg 0).copyProd (isDiscardable_copyProdTuple (fun j ↦ hg j.succ))

/-- The mass of an `n`-ary copy-product equals the product of the masses of its factors. -/
@[simp, grind =]
theorem mass_copyProdTuple {A : C} :
    ∀ {n : ℕ} {X : Fin n → C} (g : (i : Fin n) → (A ⟶ X i)),
      mass (copyProdTuple g) = ∏ i : Fin n, mass (g i)
  | 0, _, _ => by rw [copyProdTuple, mass_discard, Fin.prod_univ_zero]
  | 1, _, g => by simp [copyProdTuple]
  | m + 2, _, g => by
      rw [copyProdTuple, mass_copyProd, mass_copyProdTuple (fun j ↦ g j.succ),
        Fin.prod_univ_succ (n := m + 1)]

/-- Scaling each component `g i` by an effect `a i : Effect A` scales `copyProdTuple g` by the
product `∏ i, a i`. -/
theorem copyProdTuple_smul {A : C} :
    ∀ {n : ℕ} {X : Fin n → C} (a : Fin n → Effect A) (g : (i : Fin n) → (A ⟶ X i)),
      copyProdTuple (fun i ↦ a i • g i) = (∏ i : Fin n, a i) • copyProdTuple g
  | 0, _, _, _ => by rw [copyProdTuple, copyProdTuple, Fin.prod_univ_zero, one_smul]
  | 1, _, _, _ => by simp [copyProdTuple]
  | m + 2, _, a, g => by
      rw [copyProdTuple, copyProdTuple, copyProdTuple_smul (fun j ↦ a j.succ) (fun j ↦ g j.succ),
        copyProd_smul_left, copyProd_smul_right, ← mul_smul, Fin.prod_univ_succ (n := m + 1)]

/-- The `i`-th marginal of a morphism `f : A ⟶ tensorTuple X`, obtained by postcomposing `f` with
`projTuple X i` (discarding all other output factors). -/
def marginal {n : ℕ} {A : C} {X : Fin n → C} (f : A ⟶ tensorTuple X) (i : Fin n) : A ⟶ X i :=
  f ≫ projTuple X i

/-- Unfolding equation for `marginal`. -/
theorem marginal_def {n : ℕ} {A : C} {X : Fin n → C} (f : A ⟶ tensorTuple X) (i : Fin n) :
    marginal f i = f ≫ projTuple X i :=
  rfl

@[simp, grind =]
theorem marginal_smul {n : ℕ} {A : C} {X : Fin n → C} (a : Effect A) (f : A ⟶ tensorTuple X)
    (i : Fin n) :
    marginal (a • f) i = a • marginal f i :=
  Effect.smul_comp a f (projTuple X i)

/-- Effect-equivalent joint morphisms have effect-equivalent marginals at every index. -/
theorem EffectEquiv.marginal {n : ℕ} {A : C} {X : Fin n → C} {f₁ f₂ : A ⟶ tensorTuple X}
    (h : EffectEquiv f₁ f₂) (i : Fin n) : EffectEquiv (marginal f₁ i) (marginal f₂ i) :=
  h.comp_right (projTuple X i)

@[simp, grind =]
theorem mass_marginal {n : ℕ} {A : C} {X : Fin n → C} (f : A ⟶ tensorTuple X) (i : Fin n) :
    mass (marginal f i) = mass f :=
  mass_comp_of_isDiscardable f (isDiscardable_projTuple X i)

/-- First marginal of a binary output morphism `f : A ⟶ X ⊗ Y`, obtained by discarding `Y`. -/
def marginalFst {A X Y : C} (f : A ⟶ X ⊗ Y) : A ⟶ X :=
  f ≫ (X ◁ ε[Y]) ≫ (ρ_ X).hom

/-- Unfolding equation for `marginalFst`. -/
theorem marginalFst_def {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalFst f = f ≫ (X ◁ ε[Y]) ≫ (ρ_ X).hom :=
  rfl

/-- Second marginal of a binary output morphism `f : A ⟶ X ⊗ Y`, obtained by discarding `X`. -/
def marginalSnd {A X Y : C} (f : A ⟶ X ⊗ Y) : A ⟶ Y :=
  f ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom

/-- Unfolding equation for `marginalSnd`. -/
theorem marginalSnd_def {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalSnd f = f ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom :=
  rfl

@[simp, grind =]
theorem marginalFst_smul {A X Y : C} (a : Effect A) (f : A ⟶ X ⊗ Y) :
    marginalFst (a • f) = a • marginalFst f :=
  Effect.smul_comp a f _

@[simp, grind =]
theorem marginalSnd_smul {A X Y : C} (a : Effect A) (f : A ⟶ X ⊗ Y) :
    marginalSnd (a • f) = a • marginalSnd f :=
  Effect.smul_comp a f _

@[simp, grind =]
theorem mass_marginalFst {A X Y : C} (f : A ⟶ X ⊗ Y) :
    mass (marginalFst f) = mass f :=
  mass_comp_of_isDiscardable f
    (((IsDiscardable.discard Y).whiskerLeft X).comp (IsDiscardable.rightUnitor_hom X))

@[simp, grind =]
theorem mass_marginalSnd {A X Y : C} (f : A ⟶ X ⊗ Y) :
    mass (marginalSnd f) = mass f :=
  mass_comp_of_isDiscardable f
    (((IsDiscardable.discard X).whiskerRight Y).comp (IsDiscardable.leftUnitor_hom Y))

@[simp, grind =]
theorem marginalFst_copyProd {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    marginalFst (copyProd f g) = mass g • f := by
  rw [marginalFst_def, copyProd_def, Effect.smul_eq_right, ← id_tensorHom, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, mass_hom]

@[simp, grind =]
theorem marginalSnd_copyProd {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    marginalSnd (copyProd f g) = mass f • g := by
  rw [marginalSnd_def, copyProd_def, Effect.smul_def, ← tensorHom_id, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, mass_hom]

private theorem fin_prod_univ_erase_zero {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) :
    ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), f k = ∏ j : Fin n, f j.succ := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
  rfl

private theorem fin_prod_univ_erase_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (j : Fin n) :
    ∏ k ∈ Finset.univ.erase j.succ, f k = f 0 * ∏ l ∈ Finset.univ.erase j, f l.succ := by
  have hset :
      (Finset.univ : Finset (Fin (n + 1))).erase j.succ =
        insert 0 ((Finset.univ.erase j).map (Fin.succEmb n)) := by
    ext k
    refine Fin.cases ?_ (fun l ↦ ?_) k <;> simp [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  rw [hset, Finset.prod_insert, Finset.prod_map]
  · rfl
  · simp

/-- Marginalizing an `n`-ary copy-product `copyProdTuple g` onto coordinate `i` rescales `g i` by
the product of the masses of all remaining components `j ≠ i`. -/
theorem marginal_copyProdTuple {A : C} :
    ∀ {n : ℕ} {X : Fin n → C} (g : (i : Fin n) → (A ⟶ X i)) (i : Fin n),
      marginal (copyProdTuple g) i =
        (∏ j ∈ Finset.univ.erase i, mass (g j)) • g i
  | 0, _, _, i => i.elim0
  | 1, X, g, i => by
      cases Subsingleton.elim i 0
      change g 0 ≫ 𝟙 (X 0) = (∏ j ∈ Finset.univ.erase (0 : Fin 1), mass (g j)) • g 0
      simp
  | _ + 2, X, g, i => by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change marginalFst (copyProd (g 0) (copyProdTuple (fun k ↦ g k.succ))) = _
        rw [marginalFst_copyProd, mass_copyProdTuple, fin_prod_univ_erase_zero]
      · have hstep :
            marginal (copyProdTuple g) j.succ =
              marginalSnd (copyProd (g 0) (copyProdTuple (fun k ↦ g k.succ))) ≫
                projTuple (fun k ↦ X k.succ) j := by
          rw [marginal_def, copyProdTuple, marginalSnd_def, Category.assoc, Category.assoc]
          rfl
        rw [hstep, marginalSnd_copyProd, Effect.smul_comp, ← marginal_def,
          marginal_copyProdTuple (fun k ↦ g k.succ) j, ← mul_smul, fin_prod_univ_erase_succ]

@[simp, grind =]
theorem marginal_pair_zero {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginal (X := ![X, Y]) f 0 = marginalFst f :=
  rfl

@[simp, grind =]
theorem marginal_pair_one {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginal (X := ![X, Y]) f 1 = marginalSnd f := by
  change f ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom ≫ 𝟙 Y = f ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom
  rw [Category.comp_id]

@[simp, grind =]
theorem marginal_triple_zero {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    marginal (X := ![X, Y, Z]) f 0 = marginalFst f :=
  rfl

@[simp, grind =]
theorem marginal_triple_one {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    marginal (X := ![X, Y, Z]) f 1 = marginalFst (marginalSnd f) := by
  change f ≫ (ε[X] ▷ (Y ⊗ Z)) ≫ (λ_ (Y ⊗ Z)).hom ≫ (Y ◁ ε[Z]) ≫ (ρ_ Y).hom = _
  simp only [marginalFst_def, marginalSnd_def, Category.assoc]

@[simp, grind =]
theorem marginal_triple_two {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    marginal (X := ![X, Y, Z]) f 2 = marginalSnd (marginalSnd f) := by
  change f ≫ (ε[X] ▷ (Y ⊗ Z)) ≫ (λ_ (Y ⊗ Z)).hom ≫ (ε[Y] ▷ Z) ≫ (λ_ Z).hom ≫ 𝟙 Z = _
  simp only [marginalSnd_def, Category.comp_id, Category.assoc]

/-- A morphism `f : A ⟶ tensorTuple X` exhibits conditional independence of the outputs `X i`
given `A` if it factors as the `n`-ary copy-product `copyProdTuple g` of some family of morphisms
`g : (i : Fin n) → (A ⟶ X i)`. -/
def ExhibitsCondIndep {n : ℕ} {A : C} {X : Fin n → C} (f : A ⟶ tensorTuple X) : Prop :=
  ∃ g : (i : Fin n) → (A ⟶ X i), f = copyProdTuple g

/-- Unfolding equation for `ExhibitsCondIndep`. -/
theorem exhibitsCondIndep_def {n : ℕ} {A : C} {X : Fin n → C} (f : A ⟶ tensorTuple X) :
    ExhibitsCondIndep f = (∃ g : (i : Fin n) → (A ⟶ X i), f = copyProdTuple g) :=
  rfl

/-- Binary conditional independence of `X` and `Y` given `A` for a morphism `f : A ⟶ X ⊗ Y`. -/
def ExhibitsCondIndep₂ {A X Y : C} (f : A ⟶ X ⊗ Y) : Prop :=
  ∃ (g₁ : A ⟶ X) (g₂ : A ⟶ Y), f = copyProd g₁ g₂

/-- Unfolding equation for `ExhibitsCondIndep₂`. -/
theorem exhibitsCondIndep₂_def {A X Y : C} (f : A ⟶ X ⊗ Y) :
    ExhibitsCondIndep₂ f = (∃ (g₁ : A ⟶ X) (g₂ : A ⟶ Y), f = copyProd g₁ g₂) :=
  rfl

/-- Ternary conditional independence of `X`, `Y`, and `Z` given `A` for a morphism
`f : A ⟶ X ⊗ (Y ⊗ Z)`. -/
def ExhibitsCondIndep₃ {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) : Prop :=
  ∃ (g₁ : A ⟶ X) (g₂ : A ⟶ Y) (g₃ : A ⟶ Z), f = copyProd g₁ (copyProd g₂ g₃)

/-- Unfolding equation for `ExhibitsCondIndep₃`. -/
theorem exhibitsCondIndep₃_def {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    ExhibitsCondIndep₃ f =
      (∃ (g₁ : A ⟶ X) (g₂ : A ⟶ Y) (g₃ : A ⟶ Z), f = copyProd g₁ (copyProd g₂ g₃)) :=
  rfl

@[simp, grind =]
theorem exhibitsCondIndep_pair_iff {A X Y : C} (f : A ⟶ X ⊗ Y) :
    ExhibitsCondIndep (X := ![X, Y]) f ↔ ExhibitsCondIndep₂ f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, g 1, rfl⟩
  · rintro ⟨g₁, g₂, rfl⟩
    exact ⟨Fin.cases g₁ (Fin.cases g₂ (fun i ↦ i.elim0)), rfl⟩

@[simp, grind =]
theorem exhibitsCondIndep_triple_iff {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    ExhibitsCondIndep (X := ![X, Y, Z]) f ↔ ExhibitsCondIndep₃ f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, g 1, g 2, rfl⟩
  · rintro ⟨g₁, g₂, g₃, rfl⟩
    exact ⟨Fin.cases g₁ (Fin.cases g₂ (Fin.cases g₃ (fun i ↦ i.elim0))), rfl⟩

end ConditionalIndependence

end Papers.arxiv_2303_14049
