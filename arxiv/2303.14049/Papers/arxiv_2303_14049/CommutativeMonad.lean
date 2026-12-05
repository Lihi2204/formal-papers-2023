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

public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Papers.arxiv_2303_14049.Background
public import Papers.arxiv_2303_14049.CopyDiscard

/-!
# Commutative Monads, Affine Monads, Weakly Affine Monads, and Kleisli Independence

Formalizes commutative monads, Kock tensorial strengths, the `CopyDiscardCategory` structure on
`Kleisli T`, affine monads and Markov Kleisli categories, the internal commutative monoid on
`T(𝟙_ D)`, weakly affine monads and weakly Markov Kleisli categories, and Kleisli conditional
independence, under standard Lean axioms.

## Main declarations

* `leftStrength`, `rightStrength`, `IsCommutativeMonad`: Kock strengths and commutative monads.
* `instMonoidalCategoryKleisli`, `instBraidedCategoryKleisli`, `instSymmetricCategoryKleisli`,
  `instCopyDiscardCategoryKleisli`: monoidal, symmetric, and gs-monoidal `Kleisli T` structure.
* `IsAffineMonad`, `kleisli_markovCategory_iff_isAffineMonad`,
  `markovCategoryKleisliOfIsAffineMonad`: affine monads and Markov Kleisli categories.
* `kleisliEffectMulEquiv`, `IsWeaklyAffineMonad`, `IsAffineMonad.isWeaklyAffineMonad`,
  `isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad`: Kleisli effects and weakly affine monads.
* `fanTuple`, `laxProdTuple`, `kleisli_copyProdTuple_of`, `exhibitsCondIndep_kleisli_iff`,
  `exhibitsCondIndep₂_kleisli_iff`, `exhibitsCondIndep₃_kleisli_iff`: Kleisli conditional
  independence.

## Source correspondence

From Fritz, Gadducci, Perrone, Trotta, *Weakly Markov categories and weakly affine monads*
(`arXiv:2303.14049`):
* Sec. 2.1, Prop. 2.8 (`\label{monoidalgs}`), Def. 2.11, Prop. 2.12 (`\label{affinemarkov}`).
* Sec. 3.1 (`\label{monoids}`), Def. 3.5 (`\label{defweaklyaffine}`), Prop. 3.6
  (`\label{weaklyboth}`), Sec. 3.3.
* Sec. 4, Prop. 4.3 (`\label{indepkleisli}`), Sec. 5 (`leftStrength_whiskerLeft_toUnit`).
-/

public section
universe v u
namespace Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj ComonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj

/-! ### Tensorial strengths and commutative monads -/

section LaxMonoidalStrength
variable {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
  (T : Monad D) [T.toFunctor.LaxMonoidal]
/-- Kock's left tensorial strength `X ⊗ T Y ⟶ T (X ⊗ Y)` from `T.η` and `LaxMonoidal.μ`. -/
@[expose] def leftStrength (X Y : D) : X ⊗ T.obj Y ⟶ T.obj (X ⊗ Y) :=
  (T.η.app X ▷ T.obj Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y
theorem leftStrength_def (X Y : D) :
    leftStrength T X Y = (T.η.app X ▷ T.obj Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y := rfl
/-- Kock's right tensorial strength `T X ⊗ Y ⟶ T (X ⊗ Y)` from `T.η` and `LaxMonoidal.μ`. -/
@[expose] def rightStrength (X Y : D) : T.obj X ⊗ Y ⟶ T.obj (X ⊗ Y) :=
  (T.obj X ◁ T.η.app Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y
theorem rightStrength_def (X Y : D) :
    rightStrength T X Y = (T.obj X ◁ T.η.app Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y := rfl
@[reassoc] theorem leftStrength_natural_left {X₁ X₂ : D} (f : X₁ ⟶ X₂) (Y : D) :
    (f ▷ T.obj Y) ≫ leftStrength T X₂ Y = leftStrength T X₁ Y ≫ T.map (f ▷ Y) := by
  rw [leftStrength_def, leftStrength_def, ← comp_whiskerRight_assoc, ← Functor.id_map f,
    T.η.naturality f, Functor.id_map, comp_whiskerRight_assoc,
    Functor.LaxMonoidal.μ_natural_left, Category.assoc]
@[reassoc] theorem leftStrength_natural_right (X : D) {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    (X ◁ T.map g) ≫ leftStrength T X Y₂ = leftStrength T X Y₁ ≫ T.map (X ◁ g) := by
  rw [leftStrength_def, leftStrength_def, whisker_exchange_assoc,
    Functor.LaxMonoidal.μ_natural_right, Category.assoc]
@[reassoc] theorem leftStrength_natural {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (f ⊗ₘ T.map g) ≫ leftStrength T X₂ Y₂ = leftStrength T X₁ Y₁ ≫ T.map (f ⊗ₘ g) := by
  rw [tensorHom_def, Category.assoc, leftStrength_natural_right,
    leftStrength_natural_left_assoc, ← T.map_comp, ← tensorHom_def]
@[reassoc] theorem rightStrength_natural_left {X₁ X₂ : D} (f : X₁ ⟶ X₂) (Y : D) :
    (T.map f ▷ Y) ≫ rightStrength T X₂ Y = rightStrength T X₁ Y ≫ T.map (f ▷ Y) := by
  rw [rightStrength_def, rightStrength_def, ← whisker_exchange_assoc,
    Functor.LaxMonoidal.μ_natural_left, Category.assoc]
@[reassoc] theorem rightStrength_natural_right (X : D) {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    (T.obj X ◁ g) ≫ rightStrength T X Y₂ = rightStrength T X Y₁ ≫ T.map (X ◁ g) := by
  rw [rightStrength_def, rightStrength_def, ← whiskerLeft_comp_assoc, ← Functor.id_map g,
    T.η.naturality g, Functor.id_map, whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.μ_natural_right, Category.assoc]
@[reassoc] theorem rightStrength_natural {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (T.map f ⊗ₘ g) ≫ rightStrength T X₂ Y₂ = rightStrength T X₁ Y₁ ≫ T.map (f ⊗ₘ g) := by
  rw [tensorHom_def, Category.assoc, rightStrength_natural_right,
    rightStrength_natural_left_assoc, ← T.map_comp, ← tensorHom_def]
end LaxMonoidalStrength

/-- Positivity-type compatibility diagram from Section 5. -/
@[reassoc] theorem leftStrength_whiskerLeft_toUnit {D : Type u} [Category.{v} D]
    [CartesianMonoidalCategory.{v} D] (T : Monad D) [T.toFunctor.LaxMonoidal] (X Y : D) :
    (X ◁ T.map (toUnit Y)) ≫ leftStrength T X (𝟙_ D) =
      leftStrength T X Y ≫ T.map (X ◁ toUnit Y) := leftStrength_natural_right T X (toUnit Y)

section BraidedCommutativeMonad
variable {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] [BraidedCategory.{v} D]
@[reassoc] theorem braiding_leftStrength (T : Monad D) [T.toFunctor.LaxBraided] (X Y : D) :
    (β_ (T.obj Y) X).hom ≫ leftStrength T X Y = rightStrength T Y X ≫ T.map (β_ Y X).hom := by
  rw [leftStrength_def, rightStrength_def, ← BraidedCategory.braiding_naturality_right_assoc,
    ← Functor.LaxBraided.braided, Category.assoc]
@[reassoc] theorem braiding_rightStrength (T : Monad D) [T.toFunctor.LaxBraided] (X Y : D) :
    (β_ X (T.obj Y)).hom ≫ rightStrength T Y X = leftStrength T X Y ≫ T.map (β_ X Y).hom := by
  rw [rightStrength_def, leftStrength_def, ← BraidedCategory.braiding_naturality_left_assoc,
    ← Functor.LaxBraided.braided, Category.assoc]

/-- A commutative monad on a braided monoidal category `D` is a lax braided monad whose unit
`T.η` and multiplication `T.μ` are monoidal natural transformations. -/
class IsCommutativeMonad (T : Monad D) [T.toFunctor.LaxBraided] : Prop where
  /-- The monad unit `T.η : 𝟭 D ⟶ T.toFunctor` is monoidal. -/
  isMonoidal_η : NatTrans.IsMonoidal T.η := by infer_instance
  /-- The monad multiplication `T.μ : T.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor` is monoidal. -/
  isMonoidal_μ : NatTrans.IsMonoidal T.μ := by infer_instance
attribute [scoped instance] IsCommutativeMonad.isMonoidal_η IsCommutativeMonad.isMonoidal_μ
theorem isCommutativeMonad_iff (T : Monad D) [T.toFunctor.LaxBraided] :
    IsCommutativeMonad T ↔ NatTrans.IsMonoidal T.η ∧ NatTrans.IsMonoidal T.μ :=
  ⟨fun h ↦ ⟨h.isMonoidal_η, h.isMonoidal_μ⟩, fun ⟨hη, hμ⟩ ↦ ⟨hη, hμ⟩⟩

variable (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T]
theorem IsCommutativeMonad.ε_eq : Functor.LaxMonoidal.ε T.toFunctor = T.η.app (𝟙_ D) := by
  simpa using (NatTrans.IsMonoidal.unit (τ := T.η)).symm
@[reassoc] theorem IsCommutativeMonad.η_tensor (X Y : D) :
    (T.η.app X ⊗ₘ T.η.app Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y = T.η.app (X ⊗ Y) := by
  simpa using (NatTrans.IsMonoidal.tensor (τ := T.η) X Y).symm
@[reassoc] theorem IsCommutativeMonad.μ_tensor (X Y : D) :
    Functor.LaxMonoidal.μ T.toFunctor (T.obj X) (T.obj Y) ≫
        T.map (Functor.LaxMonoidal.μ T.toFunctor X Y) ≫ T.μ.app (X ⊗ Y) =
      (T.μ.app X ⊗ₘ T.μ.app Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y := by
  simpa using NatTrans.IsMonoidal.tensor (τ := T.μ) X Y
/-- First Kock strength factorization of `LaxMonoidal.μ`. -/
@[reassoc] theorem rightStrength_comp_map_leftStrength_comp_μ (X Y : D) :
    rightStrength T X (T.obj Y) ≫ T.map (leftStrength T X Y) ≫ T.μ.app (X ⊗ Y) =
      Functor.LaxMonoidal.μ T.toFunctor X Y := by
  have h := (T.map (T.η.app X) ⊗ₘ T.η.app (T.obj Y)) ≫= IsCommutativeMonad.μ_tensor T X Y
  rw [tensorHom_comp_tensorHom_assoc, T.right_unit X, T.left_unit Y,
    MonoidalCategory.id_tensorHom_id (T.obj X) (T.obj Y),
    Category.id_comp (Functor.LaxMonoidal.μ T.toFunctor X Y), tensorHom_def',
    Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc] at h
  simpa [rightStrength_def, leftStrength_def, T.map_comp, Category.assoc] using h
/-- Second Kock strength factorization of `LaxMonoidal.μ`. -/
@[reassoc] theorem leftStrength_comp_map_rightStrength_comp_μ (X Y : D) :
    leftStrength T (T.obj X) Y ≫ T.map (rightStrength T X Y) ≫ T.μ.app (X ⊗ Y) =
      Functor.LaxMonoidal.μ T.toFunctor X Y := by
  have h := (T.η.app (T.obj X) ⊗ₘ T.map (T.η.app Y)) ≫= IsCommutativeMonad.μ_tensor T X Y
  rw [tensorHom_comp_tensorHom_assoc, T.left_unit X, T.right_unit Y,
    MonoidalCategory.id_tensorHom_id (T.obj X) (T.obj Y),
    Category.id_comp (Functor.LaxMonoidal.μ T.toFunctor X Y), tensorHom_def,
    Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc] at h
  simpa [leftStrength_def, rightStrength_def, T.map_comp, Category.assoc] using h
/-- Kock's commutativity law for the left and right strengths of a commutative monad. -/
theorem rightStrength_comp_leftStrength_eq (X Y : D) :
    rightStrength T X (T.obj Y) ≫ T.map (leftStrength T X Y) ≫ T.μ.app (X ⊗ Y) =
      leftStrength T (T.obj X) Y ≫ T.map (rightStrength T X Y) ≫ T.μ.app (X ⊗ Y) :=
  (rightStrength_comp_map_leftStrength_comp_μ T X Y).trans
    (leftStrength_comp_map_rightStrength_comp_μ T X Y).symm
end BraidedCommutativeMonad

/-! ### Monoidal, symmetric, and gs-monoidal (`CopyDiscardCategory`) structures on `Kleisli T` -/

theorem kleisli_comp_toKleisli_map_of {D : Type u} [Category.{v} D] (T : Monad D)
    {X : Kleisli T} {A B : D} (f : X ⟶ Kleisli.mk T A) (k : A ⟶ B) :
    (f ≫ (Kleisli.Adjunction.toKleisli T).map k).of = f.of ≫ T.map k := by
  change f.of ≫ T.map (k ≫ T.η.app B) ≫ T.μ.app B = _
  rw [T.map_comp, Category.assoc, T.right_unit, Category.comp_id]
theorem kleisli_toKleisli_map_comp_of {D : Type u} [Category.{v} D] (T : Monad D)
    {A B : D} {Z : Kleisli T} (k : A ⟶ B) (f : Kleisli.mk T B ⟶ Z) :
    ((Kleisli.Adjunction.toKleisli T).map k ≫ f).of = k ≫ f.of := by
  change (k ≫ T.η.app B) ≫ T.map f.of ≫ T.μ.app Z.of = _
  rw [Category.assoc, ← T.η.naturality_assoc f.of]; simp

section BraidedKleisli
variable {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] [BraidedCategory.{v} D]
/-- Underlying monoidal structure data on `Kleisli T` for a lax braided monad `T`. -/
scoped instance instMonoidalCategoryStructKleisli (T : Monad D) [T.toFunctor.LaxBraided] :
    MonoidalCategoryStruct (Kleisli T) where
  tensorObj X Y := Kleisli.mk T (X.of ⊗ Y.of)
  tensorHom {_ Y₁ _ Y₂} f g :=
    Kleisli.Hom.mk ((f.of ⊗ₘ g.of) ≫ Functor.LaxMonoidal.μ T.toFunctor Y₁.of Y₂.of)
  whiskerLeft X {_ Y₂} g :=
    Kleisli.Hom.mk ((T.η.app X.of ⊗ₘ g.of) ≫ Functor.LaxMonoidal.μ T.toFunctor X.of Y₂.of)
  whiskerRight {_ X₂} f Y :=
    Kleisli.Hom.mk ((f.of ⊗ₘ T.η.app Y.of) ≫ Functor.LaxMonoidal.μ T.toFunctor X₂.of Y.of)
  tensorUnit := Kleisli.mk T (𝟙_ D)
  associator X Y Z := (Kleisli.Adjunction.toKleisli T).mapIso (α_ X.of Y.of Z.of)
  leftUnitor X := (Kleisli.Adjunction.toKleisli T).mapIso (λ_ X.of)
  rightUnitor X := (Kleisli.Adjunction.toKleisli T).mapIso (ρ_ X.of)
variable (T : Monad D) [T.toFunctor.LaxBraided]
@[scoped simp, scoped grind =]
theorem kleisli_tensorObj_of (X Y : Kleisli T) : (X ⊗ Y).of = X.of ⊗ Y.of := rfl
@[scoped simp, scoped grind =]
theorem kleisli_tensorUnit_of : (𝟙_ (Kleisli T)).of = 𝟙_ D := rfl
@[scoped simp, scoped grind =]
theorem kleisli_tensorHom_of {X₁ Y₁ X₂ Y₂ : Kleisli T}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).of = (f.of ⊗ₘ g.of) ≫ Functor.LaxMonoidal.μ T.toFunctor Y₁.of Y₂.of := rfl
@[scoped simp, scoped grind =]
theorem kleisli_whiskerLeft_of (X : Kleisli T) {Y₁ Y₂ : Kleisli T}
    (g : Y₁ ⟶ Y₂) :
    (X ◁ g).of = (T.η.app X.of ⊗ₘ g.of) ≫ Functor.LaxMonoidal.μ T.toFunctor X.of Y₂.of := rfl
@[scoped simp, scoped grind =]
theorem kleisli_whiskerRight_of {X₁ X₂ : Kleisli T}
    (f : X₁ ⟶ X₂) (Y : Kleisli T) :
    (f ▷ Y).of = (f.of ⊗ₘ T.η.app Y.of) ≫ Functor.LaxMonoidal.μ T.toFunctor X₂.of Y.of := rfl
theorem kleisli_whiskerLeft_of_eq_leftStrength (X : Kleisli T) {Y₁ Y₂ : Kleisli T} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).of = (X.of ◁ g.of) ≫ leftStrength T X.of Y₂.of := by
  rw [kleisli_whiskerLeft_of, leftStrength_def, tensorHom_def', Category.assoc]; rfl
theorem kleisli_whiskerRight_of_eq_rightStrength {X₁ X₂ : Kleisli T}
    (f : X₁ ⟶ X₂) (Y : Kleisli T) :
    (f ▷ Y).of = (f.of ▷ Y.of) ≫ rightStrength T X₂.of Y.of := by
  rw [kleisli_whiskerRight_of, rightStrength_def, tensorHom_def, Category.assoc]; rfl
@[scoped simp, scoped grind =]
theorem kleisli_associator_hom_of (X Y Z : Kleisli T) :
    (α_ X Y Z).hom.of = (α_ X.of Y.of Z.of).hom ≫ T.η.app (X.of ⊗ (Y.of ⊗ Z.of)) := rfl
@[scoped simp, scoped grind =]
theorem kleisli_associator_inv_of (X Y Z : Kleisli T) :
    (α_ X Y Z).inv.of = (α_ X.of Y.of Z.of).inv ≫ T.η.app ((X.of ⊗ Y.of) ⊗ Z.of) := rfl
@[scoped simp, scoped grind =]
theorem kleisli_leftUnitor_hom_of (X : Kleisli T) :
    (λ_ X).hom.of = (λ_ X.of).hom ≫ T.η.app X.of := rfl
@[scoped simp, scoped grind =]
theorem kleisli_leftUnitor_inv_of (X : Kleisli T) :
    (λ_ X).inv.of = (λ_ X.of).inv ≫ T.η.app (𝟙_ D ⊗ X.of) := rfl
@[scoped simp, scoped grind =]
theorem kleisli_rightUnitor_hom_of (X : Kleisli T) :
    (ρ_ X).hom.of = (ρ_ X.of).hom ≫ T.η.app X.of := rfl
@[scoped simp, scoped grind =]
theorem kleisli_rightUnitor_inv_of (X : Kleisli T) :
    (ρ_ X).inv.of = (ρ_ X.of).inv ≫ T.η.app (X.of ⊗ 𝟙_ D) := rfl
variable [IsCommutativeMonad T]
theorem toKleisli_map_tensorHom {X₁ Y₁ X₂ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (Kleisli.Adjunction.toKleisli T).map (f ⊗ₘ g) =
      (Kleisli.Adjunction.toKleisli T).map f ⊗ₘ (Kleisli.Adjunction.toKleisli T).map g := by
  ext; change (f ⊗ₘ g) ≫ T.η.app (Y₁ ⊗ Y₂) = _; rw [kleisli_tensorHom_of]
  simp [← IsCommutativeMonad.η_tensor, tensorHom_comp_tensorHom_assoc]
theorem toKleisli_map_whiskerLeft (X : D) {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    (Kleisli.Adjunction.toKleisli T).map (X ◁ g) =
      Kleisli.mk T X ◁ (Kleisli.Adjunction.toKleisli T).map g := by
  ext; change (X ◁ g) ≫ T.η.app (X ⊗ Y₂) = _; rw [kleisli_whiskerLeft_of]
  simp [← id_tensorHom, ← IsCommutativeMonad.η_tensor, tensorHom_comp_tensorHom_assoc]
theorem toKleisli_map_whiskerRight {X₁ X₂ : D} (f : X₁ ⟶ X₂) (Y : D) :
    (Kleisli.Adjunction.toKleisli T).map (f ▷ Y) =
      (Kleisli.Adjunction.toKleisli T).map f ▷ Kleisli.mk T Y := by
  ext; change (f ▷ Y) ≫ T.η.app (X₂ ⊗ Y) = _; rw [kleisli_whiskerRight_of]
  simp [← tensorHom_id, ← IsCommutativeMonad.η_tensor, tensorHom_comp_tensorHom_assoc]

/-- Canonical monoidal category structure on `Kleisli T` for a commutative monad `T`. -/
scoped instance instMonoidalCategoryKleisli : MonoidalCategory (Kleisli T) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ Kleisli.hom_ext (IsCommutativeMonad.η_tensor T X₁.of X₂.of))
    (id_tensorHom := fun _ {_ _} _ ↦ rfl) (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦ by
      ext
      change ((f₁.of ⊗ₘ f₂.of) ≫ Functor.LaxMonoidal.μ T.toFunctor Y₁.of Y₂.of) ≫
          T.map ((g₁.of ⊗ₘ g₂.of) ≫ Functor.LaxMonoidal.μ T.toFunctor Z₁.of Z₂.of) ≫
            T.μ.app (Z₁.of ⊗ Z₂.of) =
        ((f₁.of ≫ T.map g₁.of ≫ T.μ.app Z₁.of) ⊗ₘ (f₂.of ≫ T.map g₂.of ≫ T.μ.app Z₂.of)) ≫
          Functor.LaxMonoidal.μ T.toFunctor Z₁.of Z₂.of
      rw [T.map_comp]; simp only [Category.assoc]
      have hμ : (T.map g₁.of ⊗ₘ T.map g₂.of) ≫
            Functor.LaxMonoidal.μ T.toFunctor (T.obj Z₁.of) (T.obj Z₂.of) =
          Functor.LaxMonoidal.μ T.toFunctor Y₁.of Y₂.of ≫ T.map (g₁.of ⊗ₘ g₂.of) :=
        Functor.LaxMonoidal.μ_natural (F := T.toFunctor) g₁.of g₂.of
      rw [← Category.assoc (Functor.LaxMonoidal.μ T.toFunctor Y₁.of Y₂.of), ← hμ, Category.assoc]
      simp only [IsCommutativeMonad.μ_tensor]
      rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      ext; have hlhs : (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom).of =
          (((f₁.of ⊗ₘ f₂.of) ⊗ₘ f₃.of) ≫ (Functor.LaxMonoidal.μ T.toFunctor Y₁.of Y₂.of ▷ _)) ≫
            Functor.LaxMonoidal.μ T.toFunctor (Y₁.of ⊗ Y₂.of) Y₃.of ≫
              T.map (α_ Y₁.of Y₂.of Y₃.of).hom := by
        change (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫
            (Kleisli.Adjunction.toKleisli T).map (α_ Y₁.of Y₂.of Y₃.of).hom).of = _
        rw [kleisli_comp_toKleisli_map_of]; dsimp [instMonoidalCategoryStructKleisli]
        rw [← Category.comp_id f₃.of, ← tensorHom_comp_tensorHom_assoc, Category.comp_id,
          tensorHom_id, Category.assoc]; simp only [Category.assoc]
      have hrhs : ((α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))).of =
          (α_ X₁.of X₂.of X₃.of).hom ≫ ((f₁.of ⊗ₘ (f₂.of ⊗ₘ f₃.of)) ≫
            (_ ◁ Functor.LaxMonoidal.μ T.toFunctor Y₂.of Y₃.of)) ≫
              Functor.LaxMonoidal.μ T.toFunctor Y₁.of (Y₂.of ⊗ Y₃.of) := by
        change ((Kleisli.Adjunction.toKleisli T).map (α_ X₁.of X₂.of X₃.of).hom ≫
            (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))).of = _
        rw [kleisli_toKleisli_map_comp_of]; dsimp [instMonoidalCategoryStructKleisli]
        rw [← Category.comp_id f₁.of, ← tensorHom_comp_tensorHom_assoc, Category.comp_id,
          id_tensorHom, Category.assoc]
      rw [hlhs, hrhs, Category.assoc, Category.assoc,
        Functor.LaxMonoidal.associativity (F := T.toFunctor) Y₁.of Y₂.of Y₃.of,
        associator_naturality_assoc])
    (leftUnitor_naturality := fun {X Y} f ↦ by
      ext; have hlu := (Functor.LaxMonoidal.left_unitality (F := T.toFunctor) Y.of).symm
      change (Functor.LaxMonoidal.ε T.toFunctor ▷ T.obj Y.of) ≫
          Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) Y.of ≫ T.map (λ_ Y.of).hom = _ at hlu
      change ((𝟙 (𝟙_ (Kleisli T)) ⊗ₘ f) ≫
          (Kleisli.Adjunction.toKleisli T).map (λ_ Y.of).hom).of =
        ((Kleisli.Adjunction.toKleisli T).map (λ_ X.of).hom ≫ f).of
      rw [kleisli_comp_toKleisli_map_of, kleisli_toKleisli_map_comp_of]
      dsimp [instMonoidalCategoryStructKleisli]
      rw [Category.assoc, ← IsCommutativeMonad.ε_eq T, tensorHom_def', Category.assoc, hlu]
      exact leftUnitor_naturality f.of)
    (rightUnitor_naturality := fun {X Y} f ↦ by
      ext; have hru := (Functor.LaxMonoidal.right_unitality (F := T.toFunctor) Y.of).symm
      change (T.obj Y.of ◁ Functor.LaxMonoidal.ε T.toFunctor) ≫
          Functor.LaxMonoidal.μ T.toFunctor Y.of (𝟙_ D) ≫ T.map (ρ_ Y.of).hom = _ at hru
      change ((f ⊗ₘ 𝟙 (𝟙_ (Kleisli T))) ≫
          (Kleisli.Adjunction.toKleisli T).map (ρ_ Y.of).hom).of =
        ((Kleisli.Adjunction.toKleisli T).map (ρ_ X.of).hom ≫ f).of
      rw [kleisli_comp_toKleisli_map_of, kleisli_toKleisli_map_comp_of]
      dsimp [instMonoidalCategoryStructKleisli]
      rw [Category.assoc, ← IsCommutativeMonad.ε_eq T, tensorHom_def, Category.assoc, hru]
      exact rightUnitor_naturality f.of)
    (pentagon := fun W X Y Z ↦ Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
      let J := Kleisli.Adjunction.toKleisli T
      have h := congrArg J.map (MonoidalCategory.pentagon W.of X.of Y.of Z.of)
      rwa [J.map_comp, J.map_comp, J.map_comp, toKleisli_map_whiskerRight,
        toKleisli_map_whiskerLeft] at h)
    (triangle := fun X Y ↦ Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
      let J := Kleisli.Adjunction.toKleisli T
      have h := congrArg J.map (MonoidalCategory.triangle X.of Y.of)
      rwa [J.map_comp, toKleisli_map_whiskerLeft, toKleisli_map_whiskerRight] at h)

/-- Canonical braided monoidal structure on `Kleisli T` for a commutative monad `T`. -/
scoped instance instBraidedCategoryKleisli : BraidedCategory (Kleisli T) where
  braiding X Y := (Kleisli.Adjunction.toKleisli T).mapIso (β_ X.of Y.of)
  braiding_naturality_right X {Y Z} f := by
    ext; change ((X ◁ f) ≫ (Kleisli.Adjunction.toKleisli T).map (β_ X.of Z.of).hom).of =
      ((Kleisli.Adjunction.toKleisli T).map (β_ X.of Y.of).hom ≫ (f ▷ X)).of
    rw [kleisli_comp_toKleisli_map_of, kleisli_toKleisli_map_comp_of, kleisli_whiskerLeft_of,
      kleisli_whiskerRight_of, Category.assoc, Functor.LaxBraided.braided,
      BraidedCategory.braiding_naturality_assoc]; rfl
  braiding_naturality_left {X Y} f Z := by
    ext; change ((f ▷ Z) ≫ (Kleisli.Adjunction.toKleisli T).map (β_ Y.of Z.of).hom).of =
      ((Kleisli.Adjunction.toKleisli T).map (β_ X.of Z.of).hom ≫ (Z ◁ f)).of
    rw [kleisli_comp_toKleisli_map_of, kleisli_toKleisli_map_comp_of, kleisli_whiskerRight_of,
      kleisli_whiskerLeft_of, Category.assoc, Functor.LaxBraided.braided,
      BraidedCategory.braiding_naturality_assoc]; rfl
  hexagon_forward X Y Z := Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
    let J := Kleisli.Adjunction.toKleisli T
    have h := congrArg J.map (BraidedCategory.hexagon_forward X.of Y.of Z.of)
    rwa [J.map_comp, J.map_comp, J.map_comp, J.map_comp, toKleisli_map_whiskerRight,
      toKleisli_map_whiskerLeft] at h
  hexagon_reverse X Y Z := Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
    let J := Kleisli.Adjunction.toKleisli T
    have h := congrArg J.map (BraidedCategory.hexagon_reverse X.of Y.of Z.of)
    rwa [J.map_comp, J.map_comp, J.map_comp, J.map_comp, toKleisli_map_whiskerLeft,
      toKleisli_map_whiskerRight] at h

@[scoped simp, scoped grind =]
theorem kleisli_braiding_hom_of (X Y : Kleisli T) :
    (β_ X Y).hom.of = (β_ X.of Y.of).hom ≫ T.η.app (Y.of ⊗ X.of) := rfl
@[scoped simp, scoped grind =]
theorem kleisli_braiding_inv_of (X Y : Kleisli T) :
    (β_ X Y).inv.of = (β_ X.of Y.of).inv ≫ T.η.app (X.of ⊗ Y.of) := rfl

private theorem toKleisli_map_tensorμ (X₁ X₂ Y₁ Y₂ : D) :
    (Kleisli.Adjunction.toKleisli T).map (tensorμ X₁ X₂ Y₁ Y₂) =
      tensorμ (Kleisli.mk T X₁) (Kleisli.mk T X₂) (Kleisli.mk T Y₁) (Kleisli.mk T Y₂) := by
  let J := Kleisli.Adjunction.toKleisli T; dsimp only [tensorμ]
  rw [J.map_comp, J.map_comp, J.map_comp, J.map_comp, toKleisli_map_whiskerLeft,
    toKleisli_map_whiskerLeft, toKleisli_map_whiskerLeft, toKleisli_map_whiskerRight]; rfl
end BraidedKleisli

/-- When the ambient category `D` is symmetric monoidal, `Kleisli T` is symmetric monoidal. -/
scoped instance instSymmetricCategoryKleisli {D : Type u} [Category.{v} D]
    [MonoidalCategory.{v} D] [SymmetricCategory.{v} D] (T : Monad D) [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] : SymmetricCategory (Kleisli T) where
  symmetry X Y := let J := Kleisli.Adjunction.toKleisli T
    (J.map_comp (β_ X.of Y.of).hom (β_ Y.of X.of).hom).symm.trans
      ((congrArg J.map (SymmetricCategory.symmetry X.of Y.of)).trans (J.map_id (X.of ⊗ Y.of)))

section CartesianKleisli
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]
  (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T]

/-- Canonical internal comonoid on `X : Kleisli T` induced by `D`. -/
@[expose, instance_reducible] def kleisliComonObj (X : Kleisli T) : ComonObj X where
  counit := (Kleisli.Adjunction.toKleisli T).map (toUnit X.of)
  comul := (Kleisli.Adjunction.toKleisli T).map (lift (𝟙 X.of) (𝟙 X.of))
  counit_comul := by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    let J := Kleisli.Adjunction.toKleisli T
    change J.map Δ[X.of] ≫ (J.map ε[X.of] ▷ Kleisli.mk T X.of) = J.map (λ_ X.of).inv
    rw [← toKleisli_map_whiskerRight, ← J.map_comp, counit_comul]
  comul_counit := by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    let J := Kleisli.Adjunction.toKleisli T
    change J.map Δ[X.of] ≫ (Kleisli.mk T X.of ◁ J.map ε[X.of]) = J.map (ρ_ X.of).inv
    rw [← toKleisli_map_whiskerLeft, ← J.map_comp, comul_counit]
  comul_assoc := Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    let J := Kleisli.Adjunction.toKleisli T
    have h := congrArg J.map (comul_assoc (C := D) (X := X.of))
    rwa [J.map_comp, J.map_comp, J.map_comp, toKleisli_map_whiskerLeft,
      toKleisli_map_whiskerRight] at h

theorem kleisliIsCommComonObj (X : Kleisli T) :
    @IsCommComonObj (Kleisli T) _ _ _ X (kleisliComonObj T X) := by
  let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
  let _ : ComonObj X := kleisliComonObj T X; let J := Kleisli.Adjunction.toKleisli T
  refine { comul_comm := ?_ }; change J.map Δ[X.of] ≫ J.map (β_ X.of X.of).hom = J.map Δ[X.of]
  rw [← J.map_comp, IsCommComonObj.comul_comm]

/-- Proposition 2.8 (`\label{monoidalgs}`): `Kleisli T` is canonically gs-monoidal. -/
scoped instance instCopyDiscardCategoryKleisli : CopyDiscardCategory (Kleisli T) where
  comonObj := kleisliComonObj T; isCommComonObj := kleisliIsCommComonObj T
  copy_tensor X Y := Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    let J := Kleisli.Adjunction.toKleisli T
    have h := congrArg J.map (CopyDiscardCategory.copy_tensor X.of Y.of)
    rwa [J.map_comp, toKleisli_map_tensorHom, toKleisli_map_tensorμ] at h
  discard_tensor X Y := Kleisli.hom_ext <| congrArg Kleisli.Hom.of <| by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    let J := Kleisli.Adjunction.toKleisli T
    have h := congrArg J.map (CopyDiscardCategory.discard_tensor X.of Y.of)
    rwa [J.map_comp, toKleisli_map_tensorHom] at h
  copy_unit := by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    exact congrArg (Kleisli.Adjunction.toKleisli T).map (CopyDiscardCategory.copy_unit (C := D))
  discard_unit := by
    let _ := CartesianCopyDiscard.ofCartesianMonoidalCategory (C := D)
    let J := Kleisli.Adjunction.toKleisli T
    exact (congrArg J.map (CopyDiscardCategory.discard_unit (C := D))).trans (J.map_id (𝟙_ D))

@[scoped simp, scoped grind =]
theorem kleisli_comul_of (X : Kleisli T) :
    (Δ[X] : X ⟶ X ⊗ X).of = lift (𝟙 X.of) (𝟙 X.of) ≫ T.η.app (X.of ⊗ X.of) := rfl
@[scoped simp, scoped grind =]
theorem kleisli_counit_of (X : Kleisli T) :
    (ε[X] : X ⟶ 𝟙_ (Kleisli T)).of = toUnit X.of ≫ T.η.app (𝟙_ D) := rfl
theorem kleisli_comul_eq_toKleisli_map (X : Kleisli T) :
    (Δ[X] : X ⟶ X ⊗ X) = (Kleisli.Adjunction.toKleisli T).map (lift (𝟙 X.of) (𝟙 X.of)) := rfl
theorem kleisli_counit_eq_toKleisli_map (X : Kleisli T) :
    (ε[X] : X ⟶ 𝟙_ (Kleisli T)) = (Kleisli.Adjunction.toKleisli T).map (toUnit X.of) := rfl
@[simp, grind =] theorem kleisli_copyProd_of {X Y Z : Kleisli T} (f : X ⟶ Y) (g : X ⟶ Z) :
    (copyProd f g).of = lift f.of g.of ≫ Functor.LaxMonoidal.μ T.toFunctor Y.of Z.of := by
  rw [copyProd_def, kleisli_comul_eq_toKleisli_map, kleisli_toKleisli_map_comp_of,
    kleisli_tensorHom_of, lift_map_assoc, Category.id_comp, Category.id_comp]
@[simp, grind =] theorem kleisli_smul_of {X Y : Kleisli T} (a : Effect X) (f : X ⟶ Y) :
    (a • f).of = lift a.hom.of f.of ≫
      Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) Y.of ≫ T.map (λ_ Y.of).hom := by
  have h : a • f = copyProd a.hom f ≫ (Kleisli.Adjunction.toKleisli T).map (λ_ Y.of).hom := by
    rw [Effect.smul_def, copyProd_def, Category.assoc]; rfl
  rw [h, kleisli_comp_toKleisli_map_of, kleisli_copyProd_of, Category.assoc]; rfl
theorem kleisli_mass_of {X Y : Kleisli T} (f : X ⟶ Y) :
    (mass f).hom.of = f.of ≫ T.map (toUnit Y.of) := by
  rw [mass_hom, kleisli_counit_eq_toKleisli_map, kleisli_comp_toKleisli_map_of]
theorem kleisli_isDiscardable_iff {X Y : Kleisli T} (f : X ⟶ Y) :
    IsDiscardable f ↔ f.of ≫ T.map (toUnit Y.of) = toUnit X.of ≫ T.η.app (𝟙_ D) := by
  rw [isDiscardable_iff, Kleisli.hom_ext_iff, kleisli_counit_eq_toKleisli_map,
    kleisli_comp_toKleisli_map_of, kleisli_counit_of]
@[simp, grind =] theorem kleisli_marginalFst_of {A X Y : Kleisli T} (f : A ⟶ X ⊗ Y) :
    (marginalFst f).of = f.of ≫ T.map (fst X.of Y.of) := by
  let J := Kleisli.Adjunction.toKleisli T
  have hproj : (X ◁ ε[Y]) ≫ (ρ_ X).hom = J.map (fst X.of Y.of) := by
    rw [kleisli_counit_eq_toKleisli_map]
    change (Kleisli.mk T X.of ◁ J.map (toUnit Y.of)) ≫ J.map (ρ_ X.of).hom = J.map (fst X.of Y.of)
    rw [← toKleisli_map_whiskerLeft, ← J.map_comp]
    exact congrArg J.map (SemiCartesianMonoidalCategory.fst_def X.of Y.of).symm
  rw [marginalFst_def, hproj, kleisli_comp_toKleisli_map_of]
@[simp, grind =] theorem kleisli_marginalSnd_of {A X Y : Kleisli T} (f : A ⟶ X ⊗ Y) :
    (marginalSnd f).of = f.of ≫ T.map (snd X.of Y.of) := by
  let J := Kleisli.Adjunction.toKleisli T
  have hproj : (ε[X] ▷ Y) ≫ (λ_ Y).hom = J.map (snd X.of Y.of) := by
    rw [kleisli_counit_eq_toKleisli_map]
    change (J.map (toUnit X.of) ▷ Kleisli.mk T Y.of) ≫ J.map (λ_ Y.of).hom = J.map (snd X.of Y.of)
    rw [← toKleisli_map_whiskerRight, ← J.map_comp]
    exact congrArg J.map (SemiCartesianMonoidalCategory.snd_def X.of Y.of).symm
  rw [marginalSnd_def, hproj, kleisli_comp_toKleisli_map_of]
end CartesianKleisli

/-! ### Affine monads and Markov Kleisli categories -/

section AffineCharacterizations
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D]
/-- Definition 2.11: a monad `T` on `D` is affine if `T(𝟙_ D) ≅ 𝟙_ D`. -/
def IsAffineMonad (T : Monad D) : Prop := Nonempty (T.obj (𝟙_ D) ≅ 𝟙_ D)
theorem isAffineMonad_def (T : Monad D) : IsAffineMonad T = Nonempty (T.obj (𝟙_ D) ≅ 𝟙_ D) := by
  unfold IsAffineMonad; rfl
theorem isAffineMonad_iff_isTerminal (T : Monad D) :
    IsAffineMonad T ↔ Nonempty (Limits.IsTerminal (T.obj (𝟙_ D))) := by
  rw [isAffineMonad_def]
  exact ⟨fun ⟨e⟩ ↦ ⟨Limits.IsTerminal.ofIso isTerminalTensorUnit e.symm⟩,
    fun ⟨h⟩ ↦ ⟨Limits.IsTerminal.uniqueUpToIso h isTerminalTensorUnit⟩⟩
theorem isAffineMonad_iff_isIso_toUnit (T : Monad D) :
    IsAffineMonad T ↔ IsIso (toUnit (T.obj (𝟙_ D))) := by
  rw [isAffineMonad_def]
  exact ⟨fun ⟨e⟩ ↦ (toUnit_unique (toUnit _) e.hom).symm ▸ inferInstance,
    fun _ ↦ ⟨asIso (toUnit (T.obj (𝟙_ D)))⟩⟩
theorem isAffineMonad_iff_toUnit_comp_eta (T : Monad D) :
    IsAffineMonad T ↔ toUnit (T.obj (𝟙_ D)) ≫ T.η.app (𝟙_ D) = 𝟙 (T.obj (𝟙_ D)) := by
  rw [isAffineMonad_def]; constructor
  · rintro ⟨e⟩; have hinv : T.η.app (𝟙_ D) = e.inv := by
      rw [← cancel_mono e.hom, Iso.inv_hom_id]; exact toUnit_unique _ _
    rw [toUnit_unique (toUnit _) e.hom, hinv, e.hom_inv_id]
  · intro h; exact ⟨⟨toUnit _, T.η.app (𝟙_ D), h, toUnit_unique _ _⟩⟩
end AffineCharacterizations

section AffineKleisliMarkov
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]
  (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T]
/-- Canonical `MarkovCategory` structure on `Kleisli T` for an affine commutative monad `T`. -/
@[expose, instance_reducible]
def markovCategoryKleisliOfIsAffineMonad (h : IsAffineMonad T) : MarkovCategory (Kleisli T) where
  toCopyDiscardCategory := instCopyDiscardCategoryKleisli T
  discard_natural {X Y} f := by
    rw [← isDiscardable_iff, kleisli_isDiscardable_iff, ← Category.comp_id (f.of ≫ _),
      ← (isAffineMonad_iff_toUnit_comp_eta T).mp h, ← Category.assoc, comp_toUnit]
/-- Proposition 2.12 (`\label{affinemarkov}`): `Kleisli T` is Markov iff `T` is affine. -/
theorem kleisli_markovCategory_iff_isAffineMonad :
    (∃ m : MarkovCategory (Kleisli T),
        m.toCopyDiscardCategory = instCopyDiscardCategoryKleisli T) ↔ IsAffineMonad T :=
  ⟨fun hm ↦ by
    have hall := (exists_markovCategory_iff_forall_isDiscardable (Kleisli T)).mp hm
    rw [isAffineMonad_iff_toUnit_comp_eta]
    have hk := (kleisli_isDiscardable_iff T (Kleisli.Hom.mk (𝟙 (T.obj (𝟙_ D))))).mp (hall _)
    change 𝟙 (T.obj (𝟙_ D)) ≫ T.map (toUnit (𝟙_ D)) =
      toUnit (T.obj (𝟙_ D)) ≫ T.η.app (𝟙_ D) at hk
    rw [toUnit_unit, T.map_id, Category.comp_id] at hk; exact hk.symm,
  fun h ↦ ⟨markovCategoryKleisliOfIsAffineMonad T h, rfl⟩⟩
theorem nonempty_isTerminal_kleisli_unit_iff_isAffineMonad :
    Nonempty (Limits.IsTerminal (𝟙_ (Kleisli T))) ↔ IsAffineMonad T :=
  (exists_markovCategory_iff_isTerminal_unit (Kleisli T)).symm.trans
    (kleisli_markovCategory_iff_isAffineMonad T)
end AffineKleisliMarkov

/-! ### Kleisli effects and the internal commutative monoid on `T(𝟙_ D)` -/

section InternalMonoidUnit
variable {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] [BraidedCategory.{v} D]
  (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T]
theorem monObj_T_unit_one : (η[T.obj (𝟙_ D)] : 𝟙_ D ⟶ T.obj (𝟙_ D)) = T.η.app (𝟙_ D) := by
  change Functor.LaxMonoidal.ε T.toFunctor ≫ T.map (𝟙 (𝟙_ D)) = T.η.app (𝟙_ D)
  rw [T.map_id, Category.comp_id, IsCommutativeMonad.ε_eq]
omit [IsCommutativeMonad T] in @[scoped simp, scoped grind =]
theorem monObj_T_unit_mul :
    (μ[T.obj (𝟙_ D)] : T.obj (𝟙_ D) ⊗ T.obj (𝟙_ D) ⟶ T.obj (𝟙_ D)) =
      Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) (𝟙_ D) ≫ T.map (λ_ (𝟙_ D)).hom := rfl
end InternalMonoidUnit

section CartesianKleisliEffects
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]
  (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T]
@[grind =] theorem kleisli_effect_one_of (X : D) :
    (1 : Effect (Kleisli.mk T X)).hom.of = toUnit X ≫ T.η.app (𝟙_ D) := rfl
theorem kleisli_effect_mul_of {X : D} (a b : Effect (Kleisli.mk T X)) :
    (a * b).hom.of = lift a.hom.of b.hom.of ≫
      Functor.LaxMonoidal.μ T.toFunctor (𝟙_ D) (𝟙_ D) ≫ T.map (λ_ (𝟙_ D)).hom := by
  have h : (a * b).hom =
      copyProd a.hom b.hom ≫ (Kleisli.Adjunction.toKleisli T).map (λ_ (𝟙_ D)).hom := by
    rw [Effect.mul_hom, copyProd_def, Category.assoc]; rfl
  rw [h, kleisli_comp_toKleisli_map_of, kleisli_copyProd_of, Category.assoc]; rfl
/-- Multiplicative equivalence `Effect (Kleisli.mk T X) ≃* (X ⟶ T.obj (𝟙_ D))`. -/
@[expose] def kleisliEffectMulEquiv (X : D) : Effect (Kleisli.mk T X) ≃* (X ⟶ T.obj (𝟙_ D)) where
  toFun a := a.hom.of; invFun f := ⟨Kleisli.Hom.mk f⟩; left_inv _ := rfl; right_inv _ := rfl
  map_mul' a b := by
    change (a * b).hom.of = lift a.hom.of b.hom.of ≫ μ[T.obj (𝟙_ D)]
    rw [kleisli_effect_mul_of, monObj_T_unit_mul]
theorem kleisliEffectMulEquiv_def (X : D) :
    kleisliEffectMulEquiv T X =
      MulEquiv.mk ⟨fun a ↦ a.hom.of, fun f ↦ ⟨Kleisli.Hom.mk f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        (kleisliEffectMulEquiv T X).map_mul' := rfl
@[simp, grind =] theorem kleisliEffectMulEquiv_apply {X : D} (a : Effect (Kleisli.mk T X)) :
    kleisliEffectMulEquiv T X a = a.hom.of := rfl
@[simp, grind =] theorem kleisliEffectMulEquiv_symm_apply {X : D} (f : X ⟶ T.obj (𝟙_ D)) :
    (kleisliEffectMulEquiv T X).symm f = ⟨Kleisli.Hom.mk f⟩ := rfl
end CartesianKleisliEffects

/-! ### Weakly affine monads and weakly Markov Kleisli categories -/

section WeaklyAffineMonad
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]
/-- Definition 3.5 (`\label{defweaklyaffine}`): a commutative monad `T` is weakly affine if
`T.obj (𝟙_ D)` extends to an internal group object `GrpObj (T.obj (𝟙_ D))`. -/
def IsWeaklyAffineMonad (T : Monad D) [T.toFunctor.LaxBraided] : Prop :=
  ∃ grp : GrpObj (T.obj (𝟙_ D)), grp.toMonObj = T.toFunctor.monObjObj (𝟙_ D)
variable (T : Monad D) [T.toFunctor.LaxBraided]
theorem isWeaklyAffineMonad_def :
    IsWeaklyAffineMonad T =
      (∃ grp : GrpObj (T.obj (𝟙_ D)), grp.toMonObj = T.toFunctor.monObjObj (𝟙_ D)) := by
  unfold IsWeaklyAffineMonad; rfl
theorem isWeaklyAffineMonad_iff_forall_hom_isUnit :
    IsWeaklyAffineMonad T ↔ ∀ (X : D) (f : X ⟶ T.obj (𝟙_ D)), IsUnit f := by
  rw [isWeaklyAffineMonad_def]; exact exists_grpObj_eq_toMonObj_iff_forall_hom_isUnit _
theorem isWeaklyAffineMonad_iff_isPullback_unit :
    IsWeaklyAffineMonad T ↔
      IsPullback (μ[T.obj (𝟙_ D)] ▷ T.obj (𝟙_ D))
        ((α_ (T.obj (𝟙_ D)) (T.obj (𝟙_ D)) (T.obj (𝟙_ D))).hom ≫
          (T.obj (𝟙_ D) ◁ μ[T.obj (𝟙_ D)])) μ[T.obj (𝟙_ D)] μ[T.obj (𝟙_ D)] := by
  rw [isWeaklyAffineMonad_def]; exact (isPullback_internal_assoc_iff_exists_grpObj _).symm
theorem IsAffineMonad.isWeaklyAffineMonad (h : IsAffineMonad T) : IsWeaklyAffineMonad T := by
  rw [isWeaklyAffineMonad_iff_forall_hom_isUnit]
  obtain ⟨hT⟩ := (isAffineMonad_iff_isTerminal T).mp h
  intro X f; rw [hT.hom_ext f 1]; exact isUnit_one
variable [IsCommutativeMonad T]
/-- Right-inverse diagram from Proposition 3.6. -/
theorem kleisli_effect_mul_comp_inv_eq_one
    (grp : GrpObj (T.obj (𝟙_ D))) (hgrp : grp.toMonObj = T.toFunctor.monObjObj (𝟙_ D))
    {X : D} (a : Effect (Kleisli.mk T X)) :
    a * ⟨Kleisli.Hom.mk (a.hom.of ≫ grp.inv)⟩ = 1 := by
  apply (kleisliEffectMulEquiv T X).injective
  simp only [map_mul, kleisliEffectMulEquiv_apply, kleisli_effect_one_of, ← monObj_T_unit_one]
  change lift a.hom.of (a.hom.of ≫ grp.inv) ≫ μ[T.obj (𝟙_ D)] = toUnit X ≫ η[T.obj (𝟙_ D)]
  have hright : lift (𝟙 (T.obj (𝟙_ D))) grp.inv ≫ μ[T.obj (𝟙_ D)] =
      toUnit (T.obj (𝟙_ D)) ≫ η[T.obj (𝟙_ D)] := by
    have hr := @GrpObj.right_inv D _ _ (T.obj (𝟙_ D)) grp; rwa [hgrp] at hr
  have hfac : lift a.hom.of (a.hom.of ≫ grp.inv) =
      a.hom.of ≫ lift (𝟙 (T.obj (𝟙_ D))) grp.inv := by ext <;> simp
  rw [hfac, Category.assoc, hright, ← Category.assoc,
    toUnit_unique (a.hom.of ≫ toUnit (T.obj (𝟙_ D))) (toUnit X)]
/-- Left-inverse diagram from Proposition 3.6. -/
theorem kleisli_effect_comp_inv_mul_eq_one
    (grp : GrpObj (T.obj (𝟙_ D))) (hgrp : grp.toMonObj = T.toFunctor.monObjObj (𝟙_ D))
    {X : D} (a : Effect (Kleisli.mk T X)) :
    (⟨Kleisli.Hom.mk (a.hom.of ≫ grp.inv)⟩ : Effect (Kleisli.mk T X)) * a = 1 := by
  rw [mul_comm]; exact kleisli_effect_mul_comp_inv_eq_one T grp hgrp a
/-- Proposition 3.6 (`\label{weaklyboth}`): `Kleisli T` is weakly Markov iff `T` is
weakly affine. -/
theorem isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad :
    IsWeaklyMarkov (Kleisli T) ↔ IsWeaklyAffineMonad T := by
  rw [isWeaklyAffineMonad_def]; constructor
  · intro _; let idEff : Effect (Kleisli.mk T (T.obj (𝟙_ D))) := ⟨Kleisli.Hom.mk (𝟙 _)⟩
    refine ⟨{ toMonObj := T.toFunctor.monObjObj (𝟙_ D), inv := (idEff⁻¹).hom.of,
              left_inv := ?_, right_inv := ?_ }, rfl⟩
    · have h := congrArg (kleisliEffectMulEquiv T (T.obj (𝟙_ D))) (inv_mul_cancel idEff)
      rwa [map_mul, map_one, kleisliEffectMulEquiv_apply, kleisliEffectMulEquiv_apply] at h
    · have h := congrArg (kleisliEffectMulEquiv T (T.obj (𝟙_ D))) (mul_inv_cancel idEff)
      rwa [map_mul, map_one, kleisliEffectMulEquiv_apply, kleisliEffectMulEquiv_apply] at h
  · rintro ⟨grp, hgrp⟩; refine ⟨fun {X} a ↦ ?_⟩; let a' : Effect (Kleisli.mk T X.of) := a
    exact ⟨⟨a', ⟨Kleisli.Hom.mk (a'.hom.of ≫ grp.inv)⟩,
      kleisli_effect_mul_comp_inv_eq_one T grp hgrp a',
      kleisli_effect_comp_inv_mul_eq_one T grp hgrp a'⟩, rfl⟩
theorem IsWeaklyAffineMonad.isWeaklyMarkov_kleisli (h : IsWeaklyAffineMonad T) :
    IsWeaklyMarkov (Kleisli T) := (isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad T).mpr h
theorem kleisli_effect_inv_of_grpObj [IsWeaklyMarkov (Kleisli T)]
    (grp : GrpObj (T.obj (𝟙_ D))) (hgrp : grp.toMonObj = T.toFunctor.monObjObj (𝟙_ D))
    {X : D} (a : Effect (Kleisli.mk T X)) : (a⁻¹).hom.of = a.hom.of ≫ grp.inv :=
  congrArg (fun e : Effect (Kleisli.mk T X) ↦ e.hom.of)
    (mul_eq_one_iff_inv_eq.mp (kleisli_effect_mul_comp_inv_eq_one T grp hgrp a))
end WeaklyAffineMonad

/-! ### Conditional independence in Kleisli categories -/

section TupleCombinators
variable {D : Type u} [Category.{v} D]
/-- Right-associated cartesian fan `(h 0, …, h (n - 1)) : A ⟶ tensorTuple Y` in `D`. -/
@[expose] def fanTuple [CartesianMonoidalCategory.{v} D] {A : D} :
    {n : ℕ} → {Y : Fin n → D} → ((i : Fin n) → (A ⟶ Y i)) → (A ⟶ tensorTuple Y)
  | 0, _, _ => toUnit A | 1, _, h => h 0 | _ + 2, _, h => lift (h 0) (fanTuple (Fin.tail h))
@[simp, grind =] theorem fanTuple_zero [CartesianMonoidalCategory.{v} D] {A : D}
    {Y : Fin 0 → D} (h : (i : Fin 0) → (A ⟶ Y i)) : fanTuple h = toUnit A := rfl
@[simp, grind =] theorem fanTuple_one [CartesianMonoidalCategory.{v} D] {A : D}
    {Y : Fin 1 → D} (h : (i : Fin 1) → (A ⟶ Y i)) : fanTuple h = h 0 := rfl
@[simp, grind =] theorem fanTuple_succ_succ [CartesianMonoidalCategory.{v} D] {n : ℕ} {A : D}
    {Y : Fin (n + 2) → D} (h : (i : Fin (n + 2)) → (A ⟶ Y i)) :
    fanTuple h = lift (h 0) (fanTuple (Fin.tail h)) := rfl
/-- Right-associated iterated lax monoidal product map
`F(X 0) ⊗ ⋯ ⊗ F(X (n - 1)) ⟶ F(X 0 ⊗ ⋯ ⊗ X (n - 1))`. -/
@[expose] def laxProdTuple [MonoidalCategory.{v} D] (F : D ⥤ D) [F.LaxMonoidal] :
    {n : ℕ} → (X : Fin n → D) → (tensorTuple (fun i ↦ F.obj (X i)) ⟶ F.obj (tensorTuple X))
  | 0, _ => Functor.LaxMonoidal.ε F | 1, X => 𝟙 (F.obj (X 0))
  | _ + 2, X => (F.obj (X 0) ◁ laxProdTuple F (Fin.tail X)) ≫
      Functor.LaxMonoidal.μ F (X 0) (tensorTuple (Fin.tail X))
@[simp, grind =] theorem laxProdTuple_zero [MonoidalCategory.{v} D] (F : D ⥤ D) [F.LaxMonoidal]
    (X : Fin 0 → D) : laxProdTuple F X = Functor.LaxMonoidal.ε F := rfl
@[simp, grind =] theorem laxProdTuple_one [MonoidalCategory.{v} D] (F : D ⥤ D) [F.LaxMonoidal]
    (X : Fin 1 → D) : laxProdTuple F X = 𝟙 (F.obj (X 0)) := rfl
@[simp, grind =] theorem laxProdTuple_succ_succ [MonoidalCategory.{v} D]
    (F : D ⥤ D) [F.LaxMonoidal] {n : ℕ} (X : Fin (n + 2) → D) :
    laxProdTuple F X = (F.obj (X 0) ◁ laxProdTuple F (Fin.tail X)) ≫
      Functor.LaxMonoidal.μ F (X 0) (tensorTuple (Fin.tail X)) := rfl
theorem laxProdTuple_pair [MonoidalCategory.{v} D] (F : D ⥤ D) [F.LaxMonoidal] (X Y : D) :
    laxProdTuple F ![X, Y] = Functor.LaxMonoidal.μ F X Y := by
  change (F.obj X ◁ 𝟙 (F.obj Y)) ≫ Functor.LaxMonoidal.μ F X Y = _
  rw [whiskerLeft_id, Category.id_comp]
theorem laxProdTuple_triple [MonoidalCategory.{v} D] (F : D ⥤ D) [F.LaxMonoidal] (X Y Z : D) :
    laxProdTuple F ![X, Y, Z] =
      (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) := by
  change (F.obj X ◁ laxProdTuple F ![Y, Z]) ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) = _
  rw [laxProdTuple_pair]; rfl
end TupleCombinators

section KleisliIndep
variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]
  (T : Monad D) [T.toFunctor.LaxBraided] [IsCommutativeMonad T]
theorem kleisli_tensorTuple_of : ∀ {n : ℕ} (X : Fin n → D),
    (tensorTuple (C := Kleisli T) (fun i ↦ Kleisli.mk T (X i))).of = tensorTuple X
  | 0, _ => rfl | 1, _ => rfl
  | _ + 2, X => congrArg (X 0 ⊗ ·) (kleisli_tensorTuple_of (fun j ↦ X j.succ))
theorem kleisli_tensorTuple_eq {n : ℕ} (X : Fin n → D) :
    tensorTuple (C := Kleisli T) (fun i ↦ Kleisli.mk T (X i)) = Kleisli.mk T (tensorTuple X) := by
  rw [← Kleisli.mk_of (tensorTuple (C := Kleisli T) (fun i ↦ Kleisli.mk T (X i))),
    kleisli_tensorTuple_of]
omit [CartesianMonoidalCategory.{v} D] [BraidedCategory.{v} D]
  [T.toFunctor.LaxBraided] [IsCommutativeMonad T] in
private theorem kleisli_postcomp_eqToHom_of {A U V : Kleisli T} (f : A ⟶ U) (h : U = V) :
    (f ≫ eqToHom h).of = f.of ≫ eqToHom (congrArg (fun W : Kleisli T ↦ T.obj W.of) h) := by
  cases h; simp
omit [IsCommutativeMonad T] in
private theorem laxMonoidal_μ_comp_eqToHom {U V : D} (X₀ : D) (h : U = V) :
    Functor.LaxMonoidal.μ T.toFunctor X₀ U ≫ eqToHom (congrArg (fun W ↦ T.obj (X₀ ⊗ W)) h) =
      (T.obj X₀ ◁ eqToHom (congrArg T.obj h)) ≫ Functor.LaxMonoidal.μ T.toFunctor X₀ V := by
  cases h; simp
theorem kleisli_copyProdTuple_of {A : D} :
    ∀ {n : ℕ} {X : Fin n → D} (g : (i : Fin n) → (Kleisli.mk T A ⟶ Kleisli.mk T (X i))),
      (copyProdTuple (C := Kleisli T) (X := fun i ↦ Kleisli.mk T (X i)) g).of ≫
          eqToHom (congrArg T.obj (kleisli_tensorTuple_of T X)) =
        fanTuple (fun i ↦ (g i).of) ≫ laxProdTuple T.toFunctor X
  | 0, _, _ => by
      change (ε[Kleisli.mk T A]).of ≫ eqToHom (rfl : T.obj (𝟙_ D) = T.obj (𝟙_ D)) =
        toUnit A ≫ Functor.LaxMonoidal.ε T.toFunctor
      rw [eqToHom_refl, Category.comp_id, kleisli_counit_of, IsCommutativeMonad.ε_eq]
  | 1, _, _ => rfl
  | _ + 2, X, g => by
      let tailX : Fin (_ + 1) → D := Fin.tail X
      let tailG : (j : Fin (_ + 1)) → (Kleisli.mk T A ⟶ Kleisli.mk T (tailX j)) := Fin.tail g
      have hrec := kleisli_copyProdTuple_of (X := tailX) tailG
      change (copyProd (g 0) (copyProdTuple tailG)).of ≫
          eqToHom (congrArg (fun W ↦ T.obj (X 0 ⊗ W)) (kleisli_tensorTuple_of T tailX)) =
        lift (g 0).of (fanTuple (fun j ↦ (tailG j).of)) ≫
          (T.obj (X 0) ◁ laxProdTuple T.toFunctor tailX) ≫
            Functor.LaxMonoidal.μ T.toFunctor (X 0) (tensorTuple tailX)
      rw [kleisli_copyProd_of, Category.assoc,
        laxMonoidal_μ_comp_eqToHom T (X 0) (kleisli_tensorTuple_of T tailX),
        lift_whiskerLeft_assoc, hrec, lift_whiskerLeft_assoc]
/-- Proposition 4.3 (`\label{indepkleisli}`): `n`-ary Kleisli conditional independence. -/
theorem exhibitsCondIndep_kleisli_iff {n : ℕ} {A : D} {X : Fin n → D}
    (f : Kleisli.mk T A ⟶ tensorTuple (C := Kleisli T) (fun i ↦ Kleisli.mk T (X i))) :
    ExhibitsCondIndep (C := Kleisli T) (X := fun i ↦ Kleisli.mk T (X i)) f ↔
      ∃ g : (i : Fin n) → (A ⟶ T.obj (X i)),
        f.of ≫ eqToHom (congrArg T.obj (kleisli_tensorTuple_of T X)) =
          fanTuple g ≫ laxProdTuple T.toFunctor X := by
  rw [exhibitsCondIndep_def]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨fun i ↦ (g i).of, hg ▸ kleisli_copyProdTuple_of T g⟩,
    fun ⟨g, hg⟩ ↦ ⟨fun i ↦ Kleisli.Hom.mk (g i), Kleisli.hom_ext <|
      (cancel_mono (eqToHom (congrArg T.obj (kleisli_tensorTuple_of T X)))).mp
        (hg.trans (kleisli_copyProdTuple_of T (fun i ↦ (Kleisli.Hom.mk (g i) :
          Kleisli.mk T A ⟶ Kleisli.mk T (X i)))).symm)⟩⟩
/-- Proposition 4.3 (`\label{indepkleisli}`) for
`f : Kleisli.mk T A ⟶ Kleisli.mk T (tensorTuple X)`. -/
theorem exhibitsCondIndep_kleisli_mk_iff {n : ℕ} {A : D} {X : Fin n → D}
    (f : Kleisli.mk T A ⟶ Kleisli.mk T (tensorTuple X)) :
    ExhibitsCondIndep (C := Kleisli T) (X := fun i ↦ Kleisli.mk T (X i))
        (f ≫ eqToHom (kleisli_tensorTuple_eq T X).symm) ↔
      ∃ g : (i : Fin n) → (A ⟶ T.obj (X i)), f.of = fanTuple g ≫ laxProdTuple T.toFunctor X := by
  rw [exhibitsCondIndep_kleisli_iff]
  have heq : (f ≫ eqToHom (kleisli_tensorTuple_eq T X).symm).of ≫
      eqToHom (congrArg T.obj (kleisli_tensorTuple_of T X)) = f.of := by
    rw [kleisli_postcomp_eqToHom_of]; simp
  simp_rw [heq]
@[simp, grind =] theorem exhibitsCondIndep₂_kleisli_iff {A X Y : D}
    (f : Kleisli.mk T A ⟶ Kleisli.mk T X ⊗ Kleisli.mk T Y) :
    ExhibitsCondIndep₂ f ↔
      ∃ (g₁ : A ⟶ T.obj X) (g₂ : A ⟶ T.obj Y),
        f.of = lift g₁ g₂ ≫ Functor.LaxMonoidal.μ T.toFunctor X Y := by
  rw [exhibitsCondIndep₂_def]
  exact ⟨fun ⟨g₁, g₂, hf⟩ ↦ ⟨g₁.of, g₂.of, hf ▸ kleisli_copyProd_of T g₁ g₂⟩,
    fun ⟨g₁, g₂, hf⟩ ↦ ⟨Kleisli.Hom.mk g₁, Kleisli.Hom.mk g₂, Kleisli.hom_ext
      (hf.trans (kleisli_copyProd_of T (Kleisli.Hom.mk g₁) (Kleisli.Hom.mk g₂)).symm)⟩⟩
@[simp, grind =] theorem exhibitsCondIndep₃_kleisli_iff {A X Y Z : D}
    (f : Kleisli.mk T A ⟶ Kleisli.mk T X ⊗ (Kleisli.mk T Y ⊗ Kleisli.mk T Z)) :
    ExhibitsCondIndep₃ f ↔
      ∃ (g₁ : A ⟶ T.obj X) (g₂ : A ⟶ T.obj Y) (g₃ : A ⟶ T.obj Z),
        f.of = lift g₁ (lift g₂ g₃ ≫ Functor.LaxMonoidal.μ T.toFunctor Y Z) ≫
          Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z) := by
  rw [exhibitsCondIndep₃_def]
  exact ⟨fun ⟨g₁, g₂, g₃, hf⟩ ↦ ⟨g₁.of, g₂.of, g₃.of, by subst hf; simp [kleisli_copyProd_of]⟩,
    fun ⟨g₁, g₂, g₃, hf⟩ ↦ ⟨Kleisli.Hom.mk g₁, Kleisli.Hom.mk g₂, Kleisli.Hom.mk g₃,
      Kleisli.hom_ext (by simpa [kleisli_copyProd_of] using hf)⟩⟩
theorem exhibitsCondIndep₃_kleisli_iff_fan {A X Y Z : D}
    (f : Kleisli.mk T A ⟶ Kleisli.mk T X ⊗ (Kleisli.mk T Y ⊗ Kleisli.mk T Z)) :
    ExhibitsCondIndep₃ f ↔
      ∃ (g₁ : A ⟶ T.obj X) (g₂ : A ⟶ T.obj Y) (g₃ : A ⟶ T.obj Z),
        f.of = lift g₁ (lift g₂ g₃) ≫ (T.obj X ◁ Functor.LaxMonoidal.μ T.toFunctor Y Z) ≫
          Functor.LaxMonoidal.μ T.toFunctor X (Y ⊗ Z) := by
  rw [exhibitsCondIndep₃_kleisli_iff]; simp_rw [lift_whiskerLeft_assoc]
end KleisliIndep

end Papers.arxiv_2303_14049
