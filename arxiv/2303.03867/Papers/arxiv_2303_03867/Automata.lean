module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Boccali, Andrea Laretto, Fosco
   Loregian, Stefano Luneia, "Completeness for categories of generalized automata",
   arXiv:2303.03867, https://arxiv.org/abs/2303.03867, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.20. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Monoidal.End

import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Automata and $F$-Automata

Formalization of Section 2 of Guido Boccali, Andrea Laretto,
Fosco Loregian, and Stefano Luneia, *Completeness for categories of generalized automata*
(`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`).

We define Mealy and Moore machines in a monoidal category `(\mathcal{K}, \otimes, 1)`, their
generalizations to `F`-Mealy and `F`-Moore machines for an arbitrary endofunctor `F : K ⥤ K`,
their category structures and forgetful functors to `K`, `Endofunctor.Algebra F`,
`CostructuredArrow F O`, and `Over O`, and the interdefinability equivalences and embeddings
between classical and `F`-indexed machines.

## Main declarations

- `Papers.arxiv_2303_03867.MealyMachine`, `Papers.arxiv_2303_03867.MooreMachine`:
  Mealy and Moore machines of fixed input `I` and output `O` in a monoidal category `K`.
- `Papers.arxiv_2303_03867.FMealyMachine`, `Papers.arxiv_2303_03867.FMooreMachine`:
  generalized `F`-Mealy and `F`-Moore machines of output `O` for an endofunctor `F : K ⥤ K`.
- `Papers.arxiv_2303_03867.mealyEquivFMealyTensorRight`,
  `Papers.arxiv_2303_03867.mooreEquivFMooreTensorRight`: category equivalences identifying
  classical Mealy and Moore machines with `(· ⊗ I)`-Mealy and `(· ⊗ I)`-Moore machines.
- `Papers.arxiv_2303_03867.fMealyToEndofunctorMealy`,
  `Papers.arxiv_2303_03867.fMooreToEndofunctorMoore`: fully faithful embeddings of `F`-Mealy
  and `F`-Moore machines into Mealy and Moore machines in the monoidal category `(K ⥤ K, ⋙)`
  with input `F` and constant output `(Functor.const K).obj O` (requiring `[IsConnected K]`
  for fullness and essential-image surjectivity onto constant-carrier machines).
- `Papers.arxiv_2303_03867.DisconnectedTwoEndCat`,
  `Papers.arxiv_2303_03867.not_isConnected_disconnectedTwoEndCat`,
  `Papers.arxiv_2303_03867.not_full_fMealyToEndofunctorMealy_disconnected`,
  `Papers.arxiv_2303_03867.not_full_fMooreToEndofunctorMoore_disconnected`,
  `Papers.arxiv_2303_03867.exists_not_iso_fMealyToEndofunctorMealy_of_const`,
  `Papers.arxiv_2303_03867.exists_not_iso_fMooreToEndofunctorMoore_of_const`: counterexample
  showing that `[IsConnected K]` is necessary in Remark 2.7.

## Source correspondence

- `\label{mmach_1cells}`, `\label{mmach_2cells}`: `MealyMachine`, `MealyMachine.Hom`,
  `MealyMachine.instCategoryMealyMachine`, `MealyMachine.forget`.
- `\label{moore_1cells}`, `\label{moore_2cells}`: `MooreMachine`, `MooreMachine.Hom`,
  `MooreMachine.instCategoryMooreMachine`, `MooreMachine.forget`.
- `\label{xmealy}`: `FMealyMachine`, `FMealyMachine.Hom`,
  `FMealyMachine.instCategoryFMealyMachine`, `FMealyMachine.forget`,
  `FMealyMachine.toAlgebra`, `FMealyMachine.toCostructuredArrow`.
- `\label{xmoore}`: `FMooreMachine`, `FMooreMachine.Hom`,
  `FMooreMachine.instCategoryFMooreMachine`, `FMooreMachine.forget`,
  `FMooreMachine.toAlgebra`, `FMooreMachine.toOver`.
- Section 2.2 remark (interdefinability of notions of machine, `main-pearl.tex:258`):
  `mealyEquivFMealyTensorRight`, `mooreEquivFMooreTensorRight`, `fMealyToEndofunctorMealy`,
  `fMooreToEndofunctorMoore`, `exists_iso_fMealyToEndofunctorMealy_of_const`,
  `exists_iso_fMooreToEndofunctorMoore_of_const`, and the disconnected counterexamples
  `DisconnectedTwoEndCat`, `not_isConnected_disconnectedTwoEndCat`,
  `not_full_fMealyToEndofunctorMealy_disconnected`,
  `not_full_fMooreToEndofunctorMoore_disconnected`,
  `exists_not_iso_fMealyToEndofunctorMealy_of_const`,
  `exists_not_iso_fMooreToEndofunctorMoore_of_const`.

## Formalization notes

- **Connectedness hypothesis in Remark 2.7 (`main-pearl.tex:258`)**: Remark 2.7 states that
  `F`-Mealy and `F`-Moore machines embed as the full subcategories of Mealy and Moore
  machines in `(K ⥤ K, ⋙)` whose state carrier is a constant endofunctor
  `(Functor.const K).obj E`. While faithfulness (`instFaithfulFMealyToEndofunctorMealy`,
  `instFaithfulFMooreToEndofunctorMoore`) holds unconditionally whenever `O : K` is given
  (by evaluating components at `O`), fullness (`instFullFMealyToEndofunctorMealy`,
  `instFullFMooreToEndofunctorMoore`) and essential-image surjectivity onto constant-carrier
  machines (`exists_iso_fMealyToEndofunctorMealy_of_const`,
  `exists_iso_fMooreToEndofunctorMoore_of_const`) require `[IsConnected K]` so that natural
  transformations between constant functors have constant components across `K`. On the
  disconnected two-object category `DisconnectedTwoEndCat`
  (`not_isConnected_disconnectedTwoEndCat`), both embeddings fail to be full
  (`not_full_fMealyToEndofunctorMealy_disconnected`,
  `not_full_fMooreToEndofunctorMoore_disconnected`) and fail to capture all constant-carrier
  machines up to isomorphism (`exists_not_iso_fMealyToEndofunctorMealy_of_const`,
  `exists_not_iso_fMooreToEndofunctorMoore_of_const`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.MonoidalCategory

universe v u

section MonoidalMachines

variable (K : Type u) [Category.{v} K] [MonoidalCategory K] (I O : K)

/-- A Mealy machine of input `I` and output `O` in a monoidal category `K`, consisting of a
state object `carrier : K` equipped with a transition morphism `next : carrier ⊗ I ⟶ carrier`
and an output morphism `out : carrier ⊗ I ⟶ O`. -/
structure MealyMachine where
  /-- State space object in `K`. -/
  carrier : K
  /-- Next-state transition morphism `E ⊗ I ⟶ E`. -/
  next : carrier ⊗ I ⟶ carrier
  /-- Output morphism `E ⊗ I ⟶ O`. -/
  out : carrier ⊗ I ⟶ O

/-- A Moore machine of input `I` and output `O` in a monoidal category `K`, consisting of a
state object `carrier : K` equipped with a transition morphism `next : carrier ⊗ I ⟶ carrier`
and a state-dependent output morphism `out : carrier ⟶ O`. -/
structure MooreMachine where
  /-- State space object in `K`. -/
  carrier : K
  /-- Next-state transition morphism `E ⊗ I ⟶ E`. -/
  next : carrier ⊗ I ⟶ carrier
  /-- Output morphism `E ⟶ O`. -/
  out : carrier ⟶ O

variable {K I O}

namespace MealyMachine

/-- A morphism of Mealy machines `(E, d, s) ⟶ (T, d', s')` in `K` is a morphism
`f : E ⟶ T` commuting with the transition and output maps. -/
@[ext]
structure Hom (M N : MealyMachine K I O) where
  /-- Underlying morphism on state carriers. -/
  hom : M.carrier ⟶ N.carrier
  /-- Transition compatibility `(f ▷ I) ≫ N.next = M.next ≫ f`. -/
  next_comm : (hom ▷ I) ≫ N.next = M.next ≫ hom := by cat_disch
  /-- Output compatibility `(f ▷ I) ≫ N.out = M.out`. -/
  out_comm : (hom ▷ I) ≫ N.out = M.out := by cat_disch

attribute [reassoc (attr := simp)] Hom.next_comm Hom.out_comm

instance instCategoryMealyMachine : Category (MealyMachine K I O) where
  Hom M N := Hom M N
  id M :=
    { hom := 𝟙 M.carrier
      next_comm := by simp
      out_comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      next_comm := by rw [comp_whiskerRight_assoc, g.next_comm, f.next_comm_assoc]
      out_comm := by rw [comp_whiskerRight_assoc, g.out_comm, f.out_comm] }

@[ext]
lemma hom_ext {M N : MealyMachine K I O} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (M : MealyMachine K I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.carrier := rfl

@[simp]
lemma comp_hom {M N P : MealyMachine K I O} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of Mealy machines from an isomorphism of state carriers commuting
with the transition and output morphisms. -/
@[simps]
def isoMk {M N : MealyMachine K I O} (e : M.carrier ≅ N.carrier)
    (hnext : (e.hom ▷ I) ≫ N.next = M.next ≫ e.hom := by cat_disch)
    (hout : (e.hom ▷ I) ≫ N.out = M.out := by cat_disch) : M ≅ N where
  hom := { hom := e.hom, next_comm := hnext, out_comm := hout }
  inv :=
    { hom := e.inv
      next_comm := by
        rw [e.eq_comp_inv, Category.assoc, ← hnext, ← comp_whiskerRight_assoc,
          e.inv_hom_id, id_whiskerRight, Category.id_comp]
      out_comm := by
        rw [← hout, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable (I O) in
/-- The forgetful functor sending a Mealy machine to its state carrier in `K`. -/
@[simps]
def forget : MealyMachine K I O ⥤ K where
  obj M := M.carrier
  map f := f.hom

instance instFaithfulForget : (forget I O).Faithful where
  map_injective h := hom_ext h

instance instReflectsIsomorphismsForget : (forget I O).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.next_comm f.out_comm).isIso_hom

end MealyMachine

namespace MooreMachine

/-- A morphism of Moore machines `(E, d, s) ⟶ (T, d', s')` in `K` is a morphism
`f : E ⟶ T` commuting with the transition and state-output maps. -/
@[ext]
structure Hom (M N : MooreMachine K I O) where
  /-- Underlying morphism on state carriers. -/
  hom : M.carrier ⟶ N.carrier
  /-- Transition compatibility `(f ▷ I) ≫ N.next = M.next ≫ f`. -/
  next_comm : (hom ▷ I) ≫ N.next = M.next ≫ hom := by cat_disch
  /-- Output compatibility `f ≫ N.out = M.out`. -/
  out_comm : hom ≫ N.out = M.out := by cat_disch

attribute [reassoc (attr := simp)] Hom.next_comm Hom.out_comm

instance instCategoryMooreMachine : Category (MooreMachine K I O) where
  Hom M N := Hom M N
  id M :=
    { hom := 𝟙 M.carrier
      next_comm := by simp
      out_comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      next_comm := by rw [comp_whiskerRight_assoc, g.next_comm, f.next_comm_assoc]
      out_comm := by rw [Category.assoc, g.out_comm, f.out_comm] }

@[ext]
lemma hom_ext {M N : MooreMachine K I O} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (M : MooreMachine K I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.carrier := rfl

@[simp]
lemma comp_hom {M N P : MooreMachine K I O} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of Moore machines from an isomorphism of state carriers commuting
with the transition and output morphisms. -/
@[simps]
def isoMk {M N : MooreMachine K I O} (e : M.carrier ≅ N.carrier)
    (hnext : (e.hom ▷ I) ≫ N.next = M.next ≫ e.hom := by cat_disch)
    (hout : e.hom ≫ N.out = M.out := by cat_disch) : M ≅ N where
  hom := { hom := e.hom, next_comm := hnext, out_comm := hout }
  inv :=
    { hom := e.inv
      next_comm := by
        rw [e.eq_comp_inv, Category.assoc, ← hnext, ← comp_whiskerRight_assoc,
          e.inv_hom_id, id_whiskerRight, Category.id_comp]
      out_comm := by rw [← hout, Iso.inv_hom_id_assoc] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable (I O) in
/-- The forgetful functor sending a Moore machine to its state carrier in `K`. -/
@[simps]
def forget : MooreMachine K I O ⥤ K where
  obj M := M.carrier
  map f := f.hom

instance instFaithfulForget : (forget I O).Faithful where
  map_injective h := hom_ext h

instance instReflectsIsomorphismsForget : (forget I O).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.next_comm f.out_comm).isIso_hom

end MooreMachine

end MonoidalMachines

section EndofunctorMachines

variable {K : Type u} [Category.{v} K] (F : K ⥤ K) (O : K)

/-- An `F`-Mealy machine of output `O` for an endofunctor `F : K ⥤ K`, consisting of a state
carrier `carrier : K` and a span `carrier ⟵ F.obj carrier ⟶ O`. -/
structure FMealyMachine where
  /-- State space object in `K`. -/
  carrier : K
  /-- Transition morphism `F E ⟶ E`. -/
  next : F.obj carrier ⟶ carrier
  /-- Output morphism `F E ⟶ O`. -/
  out : F.obj carrier ⟶ O

/-- An `F`-Moore machine of output `O` for an endofunctor `F : K ⥤ K`, consisting of a state
carrier `carrier : K`, a transition morphism `F E ⟶ E`, and an output morphism `E ⟶ O`. -/
structure FMooreMachine where
  /-- State space object in `K`. -/
  carrier : K
  /-- Transition morphism `F E ⟶ E`. -/
  next : F.obj carrier ⟶ carrier
  /-- Output morphism `E ⟶ O`. -/
  out : carrier ⟶ O

variable {F O}

namespace FMealyMachine

/-- A morphism of `F`-Mealy machines `(E, d, s) ⟶ (T, d', s')` is a morphism `f : E ⟶ T`
in `K` such that `F f ≫ d' = d ≫ f` and `F f ≫ s' = s`. -/
@[ext]
structure Hom (M N : FMealyMachine F O) where
  /-- Underlying morphism on state carriers. -/
  hom : M.carrier ⟶ N.carrier
  /-- `F`-algebra transition compatibility `F.map hom ≫ N.next = M.next ≫ hom`. -/
  next_comm : F.map hom ≫ N.next = M.next ≫ hom := by cat_disch
  /-- Output compatibility `F.map hom ≫ N.out = M.out`. -/
  out_comm : F.map hom ≫ N.out = M.out := by cat_disch

attribute [reassoc (attr := simp)] Hom.next_comm Hom.out_comm

instance instCategoryFMealyMachine : Category (FMealyMachine F O) where
  Hom M N := Hom M N
  id M :=
    { hom := 𝟙 M.carrier
      next_comm := by simp
      out_comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      next_comm := by rw [F.map_comp, Category.assoc, g.next_comm, f.next_comm_assoc]
      out_comm := by rw [F.map_comp, Category.assoc, g.out_comm, f.out_comm] }

@[ext]
lemma hom_ext {M N : FMealyMachine F O} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (M : FMealyMachine F O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.carrier := rfl

@[simp]
lemma comp_hom {M N P : FMealyMachine F O} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of `F`-Mealy machines from an isomorphism of state carriers
commuting with the transition and output morphisms. -/
@[simps]
def isoMk {M N : FMealyMachine F O} (e : M.carrier ≅ N.carrier)
    (hnext : F.map e.hom ≫ N.next = M.next ≫ e.hom := by cat_disch)
    (hout : F.map e.hom ≫ N.out = M.out := by cat_disch) : M ≅ N where
  hom := { hom := e.hom, next_comm := hnext, out_comm := hout }
  inv :=
    { hom := e.inv
      next_comm := by
        rw [e.eq_comp_inv, Category.assoc, ← hnext, ← F.map_comp_assoc,
          e.inv_hom_id, F.map_id, Category.id_comp]
      out_comm := by
        rw [← hout, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable (F O)

/-- The forgetful functor sending an `F`-Mealy machine to its underlying carrier object in `K`. -/
@[simps, implicit_reducible]
def forget : FMealyMachine F O ⥤ K where
  obj M := M.carrier
  map f := f.hom

/-- Projection from `F`-Mealy machines to the category `Endofunctor.Algebra F`. -/
@[simps]
def toAlgebra : FMealyMachine F O ⥤ Endofunctor.Algebra F where
  obj M := { a := M.carrier, str := M.next }
  map f := { f := f.hom, h := f.next_comm }

/-- Projection from `F`-Mealy machines to the costructured arrow category
`CostructuredArrow F O`. -/
@[simps]
def toCostructuredArrow : FMealyMachine F O ⥤ CostructuredArrow F O where
  obj M := CostructuredArrow.mk M.out
  map f := CostructuredArrow.homMk f.hom f.out_comm

theorem toAlgebra_comp_forget :
    toAlgebra F O ⋙ Endofunctor.Algebra.forget F = forget F O := rfl

theorem toCostructuredArrow_comp_proj :
    toCostructuredArrow F O ⋙ CostructuredArrow.proj F O = forget F O := rfl

instance instFaithfulForget : (forget F O).Faithful where
  map_injective h := hom_ext h

instance instReflectsIsomorphismsForget : (forget F O).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.next_comm f.out_comm).isIso_hom

end FMealyMachine

namespace FMooreMachine

/-- A morphism of `F`-Moore machines `(E, d, s) ⟶ (T, d', s')` is a morphism `f : E ⟶ T`
in `K` such that `F f ≫ d' = d ≫ f` and `f ≫ s' = s`. -/
@[ext]
structure Hom (M N : FMooreMachine F O) where
  /-- Underlying morphism on state carriers. -/
  hom : M.carrier ⟶ N.carrier
  /-- `F`-algebra transition compatibility `F.map hom ≫ N.next = M.next ≫ hom`. -/
  next_comm : F.map hom ≫ N.next = M.next ≫ hom := by cat_disch
  /-- Output compatibility `hom ≫ N.out = M.out`. -/
  out_comm : hom ≫ N.out = M.out := by cat_disch

attribute [reassoc (attr := simp)] Hom.next_comm Hom.out_comm

instance instCategoryFMooreMachine : Category (FMooreMachine F O) where
  Hom M N := Hom M N
  id M :=
    { hom := 𝟙 M.carrier
      next_comm := by simp
      out_comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      next_comm := by rw [F.map_comp, Category.assoc, g.next_comm, f.next_comm_assoc]
      out_comm := by rw [Category.assoc, g.out_comm, f.out_comm] }

@[ext]
lemma hom_ext {M N : FMooreMachine F O} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (M : FMooreMachine F O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.carrier := rfl

@[simp]
lemma comp_hom {M N P : FMooreMachine F O} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of `F`-Moore machines from an isomorphism of state carriers
commuting with the transition and output morphisms. -/
@[simps]
def isoMk {M N : FMooreMachine F O} (e : M.carrier ≅ N.carrier)
    (hnext : F.map e.hom ≫ N.next = M.next ≫ e.hom := by cat_disch)
    (hout : e.hom ≫ N.out = M.out := by cat_disch) : M ≅ N where
  hom := { hom := e.hom, next_comm := hnext, out_comm := hout }
  inv :=
    { hom := e.inv
      next_comm := by
        rw [e.eq_comp_inv, Category.assoc, ← hnext, ← F.map_comp_assoc,
          e.inv_hom_id, F.map_id, Category.id_comp]
      out_comm := by rw [← hout, Iso.inv_hom_id_assoc] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable (F O)

/-- The forgetful functor sending an `F`-Moore machine to its underlying carrier object in `K`. -/
@[simps, implicit_reducible]
def forget : FMooreMachine F O ⥤ K where
  obj M := M.carrier
  map f := f.hom

/-- Projection from `F`-Moore machines to the category `Endofunctor.Algebra F`. -/
@[simps]
def toAlgebra : FMooreMachine F O ⥤ Endofunctor.Algebra F where
  obj M := { a := M.carrier, str := M.next }
  map f := { f := f.hom, h := f.next_comm }

/-- Projection from `F`-Moore machines to the slice category `Over O`. -/
@[simps]
def toOver : FMooreMachine F O ⥤ Over O where
  obj M := Over.mk M.out
  map f := Over.homMk f.hom f.out_comm

theorem toAlgebra_comp_forget :
    toAlgebra F O ⋙ Endofunctor.Algebra.forget F = forget F O := rfl

theorem toOver_comp_forget :
    toOver F O ⋙ Over.forget O = forget F O := rfl

instance instFaithfulForget : (forget F O).Faithful where
  map_injective h := hom_ext h

instance instReflectsIsomorphismsForget : (forget F O).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.next_comm f.out_comm).isIso_hom

end FMooreMachine

end EndofunctorMachines

section Interdefinability

variable (K : Type u) [Category.{v} K]

/-- Equivalence of categories identifying classical Mealy machines of input `I` and output `O`
in a monoidal category `K` with `(· ⊗ I)`-Mealy machines of output `O`. -/
@[simps]
def mealyEquivFMealyTensorRight [MonoidalCategory K] (I O : K) :
    MealyMachine K I O ≌ FMealyMachine (MonoidalCategory.tensorRight I) O where
  functor :=
    { obj := fun M ↦ ⟨M.carrier, M.next, M.out⟩
      map := fun f ↦ ⟨f.hom, f.next_comm, f.out_comm⟩ }
  inverse :=
    { obj := fun M ↦ ⟨M.carrier, M.next, M.out⟩
      map := fun f ↦ ⟨f.hom, f.next_comm, f.out_comm⟩ }
  unitIso := NatIso.ofComponents fun M ↦ MealyMachine.isoMk (Iso.refl M.carrier)
  counitIso := NatIso.ofComponents fun M ↦ FMealyMachine.isoMk (Iso.refl M.carrier)

/-- Equivalence of categories identifying classical Moore machines of input `I` and output `O`
in a monoidal category `K` with `(· ⊗ I)`-Moore machines of output `O`. -/
@[simps]
def mooreEquivFMooreTensorRight [MonoidalCategory K] (I O : K) :
    MooreMachine K I O ≌ FMooreMachine (MonoidalCategory.tensorRight I) O where
  functor :=
    { obj := fun M ↦ ⟨M.carrier, M.next, M.out⟩
      map := fun f ↦ ⟨f.hom, f.next_comm, f.out_comm⟩ }
  inverse :=
    { obj := fun M ↦ ⟨M.carrier, M.next, M.out⟩
      map := fun f ↦ ⟨f.hom, f.next_comm, f.out_comm⟩ }
  unitIso := NatIso.ofComponents fun M ↦ MooreMachine.isoMk (Iso.refl M.carrier)
  counitIso := NatIso.ofComponents fun M ↦ FMooreMachine.isoMk (Iso.refl M.carrier)

section EndofunctorEmbedding

attribute [local instance] endofunctorMonoidalCategory

/-- Embedding of `F`-Mealy machines of output `O` into Mealy machines in the monoidal category
`(K ⥤ K, ⋙)` with input `F` and output `(Functor.const K).obj O`, sending `E` to the
constant endofunctor `(Functor.const K).obj E`. -/
@[simps]
def fMealyToEndofunctorMealy (F : K ⥤ K) (O : K) :
    FMealyMachine F O ⥤ MealyMachine (K ⥤ K) F ((Functor.const K).obj O) where
  obj M :=
    { carrier := (Functor.const K).obj M.carrier
      next := { app := fun _ ↦ M.next }
      out := { app := fun _ ↦ M.out } }
  map f :=
    { hom := (Functor.const K).map f.hom
      next_comm := by
        ext X
        exact f.next_comm
      out_comm := by
        ext X
        exact f.out_comm }

instance instFaithfulFMealyToEndofunctorMealy (F : K ⥤ K) (O : K) :
    (fMealyToEndofunctorMealy K F O).Faithful where
  map_injective {M N f g} h := by
    apply FMealyMachine.hom_ext
    exact congrArg (fun α : (Functor.const K).obj M.carrier ⟶ (Functor.const K).obj N.carrier ↦
      α.app O) (congrArg MealyMachine.Hom.hom h)

instance instFullFMealyToEndofunctorMealy (F : K ⥤ K) (O : K) [IsConnected K] :
    (fMealyToEndofunctorMealy K F O).Full where
  map_surjective {M N} φ := by
    let X₀ : K := Classical.arbitrary K
    refine ⟨⟨φ.hom.app X₀, ?_, ?_⟩, ?_⟩
    · exact NatTrans.congr_app φ.next_comm X₀
    · exact NatTrans.congr_app φ.out_comm X₀
    · ext Y
      let g : K → (M.carrier ⟶ N.carrier) := fun Z ↦ φ.hom.app Z
      refine constant_of_preserves_morphisms g (fun A B f ↦ ?_) X₀ Y
      have h : g A ≫ 𝟙 N.carrier = 𝟙 M.carrier ≫ g B := (φ.hom.naturality f).symm
      exact (Category.comp_id (g A)).symm.trans (h.trans (Category.id_comp (g B)))

/-- Embedding of `F`-Moore machines of output `O` into Moore machines in the monoidal category
`(K ⥤ K, ⋙)` with input `F` and output `(Functor.const K).obj O`, sending `E` to the
constant endofunctor `(Functor.const K).obj E`. -/
@[simps]
def fMooreToEndofunctorMoore (F : K ⥤ K) (O : K) :
    FMooreMachine F O ⥤ MooreMachine (K ⥤ K) F ((Functor.const K).obj O) where
  obj M :=
    { carrier := (Functor.const K).obj M.carrier
      next := { app := fun _ ↦ M.next }
      out := { app := fun _ ↦ M.out } }
  map f :=
    { hom := (Functor.const K).map f.hom
      next_comm := by
        ext X
        exact f.next_comm
      out_comm := by
        ext X
        exact f.out_comm }

instance instFaithfulFMooreToEndofunctorMoore (F : K ⥤ K) (O : K) :
    (fMooreToEndofunctorMoore K F O).Faithful where
  map_injective {M N f g} h := by
    apply FMooreMachine.hom_ext
    exact congrArg (fun α : (Functor.const K).obj M.carrier ⟶ (Functor.const K).obj N.carrier ↦
      α.app O) (congrArg MooreMachine.Hom.hom h)

instance instFullFMooreToEndofunctorMoore (F : K ⥤ K) (O : K) [IsConnected K] :
    (fMooreToEndofunctorMoore K F O).Full where
  map_surjective {M N} φ := by
    let X₀ : K := Classical.arbitrary K
    refine ⟨⟨φ.hom.app X₀, ?_, ?_⟩, ?_⟩
    · exact NatTrans.congr_app φ.next_comm X₀
    · exact NatTrans.congr_app φ.out_comm X₀
    · ext Y
      let g : K → (M.carrier ⟶ N.carrier) := fun Z ↦ φ.hom.app Z
      refine constant_of_preserves_morphisms g (fun A B f ↦ ?_) X₀ Y
      have h : g A ≫ 𝟙 N.carrier = 𝟙 M.carrier ≫ g B := (φ.hom.naturality f).symm
      exact (Category.comp_id (g A)).symm.trans (h.trans (Category.id_comp (g B)))

/-- Essential-image characterization for `fMealyToEndofunctorMealy` (Section 2.2 Remark,
`main-pearl.tex:258`): when `K` is connected, every Mealy machine in `(K ⥤ K, ⋙)` with input `F`,
constant output `(Functor.const K).obj O`, and state endofunctor isomorphic to a constant
endofunctor `(Functor.const K).obj E` lies in the essential image of `fMealyToEndofunctorMealy`. -/
theorem exists_iso_fMealyToEndofunctorMealy_of_const {F : K ⥤ K} {O : K} [IsConnected K]
    (M : MealyMachine (K ⥤ K) F ((Functor.const K).obj O))
    (E : K) (e : M.carrier ≅ (Functor.const K).obj E) :
    ∃ M₀ : FMealyMachine F O, Nonempty ((fMealyToEndofunctorMealy K F O).obj M₀ ≅ M) := by
  let X₀ : K := Classical.arbitrary K
  let d' : (Functor.const K).obj E ⊗ F ⟶ (Functor.const K).obj E := (e.inv ▷ F) ≫ M.next ≫ e.hom
  let s' : (Functor.const K).obj E ⊗ F ⟶ (Functor.const K).obj O := (e.inv ▷ F) ≫ M.out
  let M₀ : FMealyMachine F O := ⟨E, d'.app X₀, s'.app X₀⟩
  have hd : ((fMealyToEndofunctorMealy K F O).obj M₀).next = d' := by
    ext Y
    let g : K → (F.obj E ⟶ E) := fun Z ↦ d'.app Z
    refine constant_of_preserves_morphisms g (fun A B f ↦ ?_) X₀ Y
    have hnat : F.map (𝟙 E) ≫ g B = g A ≫ 𝟙 E := d'.naturality f
    simpa [F.map_id] using hnat.symm
  have hs : ((fMealyToEndofunctorMealy K F O).obj M₀).out = s' := by
    ext Y
    let g : K → (F.obj E ⟶ O) := fun Z ↦ s'.app Z
    refine constant_of_preserves_morphisms g (fun A B f ↦ ?_) X₀ Y
    have hnat : F.map (𝟙 E) ≫ g B = g A ≫ 𝟙 O := s'.naturality f
    simpa [F.map_id] using hnat.symm
  refine ⟨M₀, ⟨MealyMachine.isoMk e.symm ?_ hs.symm⟩⟩
  have hnext : (e.inv ▷ F) ≫ M.next = d' ≫ e.inv := by
    dsimp only [d']
    simp
  rw [← hd] at hnext
  exact hnext

/-- Essential-image characterization for `fMooreToEndofunctorMoore` (Section 2.2 Remark,
`main-pearl.tex:258`): when `K` is connected, every Moore machine in `(K ⥤ K, ⋙)` with input `F`,
constant output `(Functor.const K).obj O`, and state endofunctor isomorphic to a constant
endofunctor `(Functor.const K).obj E` lies in the essential image of `fMooreToEndofunctorMoore`. -/
theorem exists_iso_fMooreToEndofunctorMoore_of_const {F : K ⥤ K} {O : K} [IsConnected K]
    (M : MooreMachine (K ⥤ K) F ((Functor.const K).obj O))
    (E : K) (e : M.carrier ≅ (Functor.const K).obj E) :
    ∃ M₀ : FMooreMachine F O, Nonempty ((fMooreToEndofunctorMoore K F O).obj M₀ ≅ M) := by
  let X₀ : K := Classical.arbitrary K
  let d' : (Functor.const K).obj E ⊗ F ⟶ (Functor.const K).obj E := (e.inv ▷ F) ≫ M.next ≫ e.hom
  let s' : (Functor.const K).obj E ⟶ (Functor.const K).obj O := e.inv ≫ M.out
  let M₀ : FMooreMachine F O := ⟨E, d'.app X₀, s'.app X₀⟩
  have hd : ((fMooreToEndofunctorMoore K F O).obj M₀).next = d' := by
    ext Y
    let g : K → (F.obj E ⟶ E) := fun Z ↦ d'.app Z
    refine constant_of_preserves_morphisms g (fun A B f ↦ ?_) X₀ Y
    have hnat : F.map (𝟙 E) ≫ g B = g A ≫ 𝟙 E := d'.naturality f
    simpa [F.map_id] using hnat.symm
  have hs : ((fMooreToEndofunctorMoore K F O).obj M₀).out = s' := by
    ext Y
    let g : K → (E ⟶ O) := fun Z ↦ s'.app Z
    refine constant_of_preserves_morphisms g (fun A B f ↦ ?_) X₀ Y
    have hnat : 𝟙 E ≫ g B = g A ≫ 𝟙 O := s'.naturality f
    simpa using hnat.symm
  refine ⟨M₀, ⟨MooreMachine.isoMk e.symm ?_ hs.symm⟩⟩
  have hnext : (e.inv ▷ F) ≫ M.next = d' ≫ e.inv := by
    dsimp only [d']
    simp
  rw [← hd] at hnext
  exact hnext

section DisconnectedCounterexample

/-- A concrete two-object disconnected category whose `left` object has endomorphism monoid
`(Fin 2, *)` and whose `right` object has trivial endomorphism monoid `PUnit`, with no
morphisms between `left` and `right`. -/
inductive DisconnectedTwoEndCat : Type
  /-- Object with endomorphism monoid `(Fin 2, *)`. -/
  | left
  /-- Object with trivial endomorphism monoid `PUnit`. -/
  | right

private lemma fin2_one_mul (x : Fin 2) : (1 : Fin 2) * x = x := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · omega

private lemma fin2_mul_one (x : Fin 2) : x * (1 : Fin 2) = x := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · omega

private lemma fin2_mul_assoc (x y z : Fin 2) : (x * y) * z = x * (y * z) := by
  rcases x with ⟨_ | _ | nx, hnx⟩ <;>
    rcases y with ⟨_ | _ | ny, hny⟩ <;>
    rcases z with ⟨_ | _ | nz, hnz⟩ <;>
    first | rfl | omega

private lemma fin2_zero_mul (x : Fin 2) : (0 : Fin 2) * x = 0 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · omega

private lemma fin2_mul_zero (x : Fin 2) : x * (0 : Fin 2) = 0 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · omega

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  decide

private lemma fin2_eq_one_of_mul_eq_one {x y : Fin 2} (h : x * y = 1) : x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · change (0 : Fin 2) * y = 1 at h
    rw [fin2_zero_mul] at h
    exact absurd h.symm fin2_one_ne_zero
  · rfl
  · omega

/-- Category structure on `DisconnectedTwoEndCat` with `(Fin 2, *)` as endomorphisms of `left`,
`PUnit` as endomorphisms of `right`, and empty hom-types between `left` and `right`. -/
instance instCategoryDisconnectedTwoEndCat : Category DisconnectedTwoEndCat where
  Hom X Y :=
    match X, Y with
    | .left, .left => Fin 2
    | .right, .right => PUnit
    | .left, .right => Empty
    | .right, .left => Empty
  id X :=
    match X with
    | .left => (1 : Fin 2)
    | .right => PUnit.unit
  comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | .left, .left, .left, f, g => f * g
    | .right, .right, .right, _, _ => PUnit.unit
    | .left, .left, .right, _, g => Empty.elim g
    | .left, .right, .left, f, _ => Empty.elim f
    | .left, .right, .right, f, _ => Empty.elim f
    | .right, .left, .left, f, _ => Empty.elim f
    | .right, .left, .right, f, _ => Empty.elim f
    | .right, .right, .left, _, g => Empty.elim g
  id_comp {X Y} f := by
    cases X <;> cases Y
    · exact fin2_one_mul f
    · exact Empty.elim f
    · exact Empty.elim f
    · cases f; rfl
  comp_id {X Y} f := by
    cases X <;> cases Y
    · exact fin2_mul_one f
    · exact Empty.elim f
    · exact Empty.elim f
    · cases f; rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first
      | exact fin2_mul_assoc f g h
      | rfl
      | exact Empty.elim f
      | exact Empty.elim g
      | exact Empty.elim h

/-- `DisconnectedTwoEndCat` is not connected, since there are no morphisms between `left`
and `right`. -/
theorem not_isConnected_disconnectedTwoEndCat : ¬ IsConnected DisconnectedTwoEndCat := by
  intro h
  have : IsConnected DisconnectedTwoEndCat := h
  let f : DisconnectedTwoEndCat → Bool
    | .left => false
    | .right => true
  have hconst : f .left = f .right := by
    refine constant_of_preserves_morphisms f (fun A B g ↦ ?_) .left .right
    cases A <;> cases B
    · rfl
    · exact Empty.elim g
    · exact Empty.elim g
    · rfl
  exact Bool.false_ne_true hconst

private def disconnectedStepNatTrans :
    (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left ⟶
      (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left where
  app
    | .left => (1 : Fin 2)
    | .right => (0 : Fin 2)
  naturality {X Y} f := by
    cases X <;> cases Y
    · simp
    · exact Empty.elim f
    · exact Empty.elim f
    · simp

/-- Without connectedness, `fMealyToEndofunctorMealy` need not be full: over
`DisconnectedTwoEndCat` with `F = 𝟭 DisconnectedTwoEndCat` and `O = .left`, the endomorphism
of `(fMealyToEndofunctorMealy ...).obj ⟨.left, 0, 0⟩` with components `1` at `left` and `0`
at `right` has no preimage under `map`. -/
theorem not_full_fMealyToEndofunctorMealy_disconnected :
    ¬ (fMealyToEndofunctorMealy DisconnectedTwoEndCat (𝟭 DisconnectedTwoEndCat) .left).Full := by
  intro hfull
  let M₀ : FMealyMachine (𝟭 DisconnectedTwoEndCat) .left := ⟨.left, (0 : Fin 2), (0 : Fin 2)⟩
  let φ :
      (fMealyToEndofunctorMealy DisconnectedTwoEndCat (𝟭 DisconnectedTwoEndCat) .left).obj M₀ ⟶
        (fMealyToEndofunctorMealy DisconnectedTwoEndCat (𝟭 DisconnectedTwoEndCat) .left).obj M₀ :=
    { hom := disconnectedStepNatTrans
      next_comm := by
        ext X
        cases X
        · change (1 : Fin 2) * 0 = 0 * 1
          rfl
        · change (0 : Fin 2) * 0 = 0 * 0
          rfl
      out_comm := by
        ext X
        cases X
        · change (1 : Fin 2) * 0 = 0
          rfl
        · change (0 : Fin 2) * 0 = 0
          rfl }
  obtain ⟨f, hf⟩ := hfull.map_surjective φ
  have hleft := NatTrans.congr_app (congrArg MealyMachine.Hom.hom hf) .left
  have hright := NatTrans.congr_app (congrArg MealyMachine.Hom.hom hf) .right
  exact fin2_one_ne_zero (hleft.symm.trans hright)

/-- Without connectedness, `fMooreToEndofunctorMoore` need not be full: over
`DisconnectedTwoEndCat` with `F = 𝟭 DisconnectedTwoEndCat` and `O = .left`, the endomorphism
of `(fMooreToEndofunctorMoore ...).obj ⟨.left, 0, 0⟩` with components `1` at `left` and `0`
at `right` has no preimage under `map`. -/
theorem not_full_fMooreToEndofunctorMoore_disconnected :
    ¬ (fMooreToEndofunctorMoore DisconnectedTwoEndCat (𝟭 DisconnectedTwoEndCat) .left).Full := by
  intro hfull
  let M₀ : FMooreMachine (𝟭 DisconnectedTwoEndCat) .left := ⟨.left, (0 : Fin 2), (0 : Fin 2)⟩
  let φ :
      (fMooreToEndofunctorMoore DisconnectedTwoEndCat (𝟭 DisconnectedTwoEndCat) .left).obj M₀ ⟶
        (fMooreToEndofunctorMoore DisconnectedTwoEndCat (𝟭 DisconnectedTwoEndCat) .left).obj M₀ :=
    { hom := disconnectedStepNatTrans
      next_comm := by
        ext X
        cases X
        · change (1 : Fin 2) * 0 = 0 * 1
          rfl
        · change (0 : Fin 2) * 0 = 0 * 0
          rfl
      out_comm := by
        ext X
        cases X
        · change (1 : Fin 2) * 0 = 0
          rfl
        · change (0 : Fin 2) * 0 = 0
          rfl }
  obtain ⟨f, hf⟩ := hfull.map_surjective φ
  have hleft := NatTrans.congr_app (congrArg MooreMachine.Hom.hom hf) .left
  have hright := NatTrans.congr_app (congrArg MooreMachine.Hom.hom hf) .right
  exact fin2_one_ne_zero (hleft.symm.trans hright)

private def disconnectedCounterexampleNext :
    ((Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left ⊗
        𝟭 DisconnectedTwoEndCat) ⟶
      (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left where
  app
    | .left => (1 : Fin 2)
    | .right => (0 : Fin 2)
  naturality {X Y} f := by
    cases X <;> cases Y
    · simp
    · exact Empty.elim f
    · exact Empty.elim f
    · simp

private def disconnectedCounterexampleMealyOut :
    ((Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left ⊗
        𝟭 DisconnectedTwoEndCat) ⟶
      (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left where
  app _ := (0 : Fin 2)
  naturality {X Y} f := by
    cases X <;> cases Y
    · simp
    · exact Empty.elim f
    · exact Empty.elim f
    · simp

private def disconnectedCounterexampleMooreOut :
    (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left ⟶
      (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left where
  app _ := (0 : Fin 2)
  naturality {X Y} f := by
    cases X <;> cases Y
    · simp
    · exact Empty.elim f
    · exact Empty.elim f
    · simp

private lemma disconnected_no_machine_iso (E : DisconnectedTwoEndCat)
    (d₀ : (𝟭 DisconnectedTwoEndCat).obj E ⟶ E)
    (eHom : (Functor.const DisconnectedTwoEndCat).obj E ⟶
      (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left)
    (eInv : (Functor.const DisconnectedTwoEndCat).obj DisconnectedTwoEndCat.left ⟶
      (Functor.const DisconnectedTwoEndCat).obj E)
    (hinv : eHom ≫ eInv = 𝟙 _)
    (hnext : (eHom ▷ 𝟭 DisconnectedTwoEndCat) ≫ disconnectedCounterexampleNext =
      ({ app := fun _ ↦ d₀ } :
        ((Functor.const DisconnectedTwoEndCat).obj E ⊗ 𝟭 DisconnectedTwoEndCat) ⟶
          (Functor.const DisconnectedTwoEndCat).obj E) ≫ eHom) :
    False := by
  cases E
  · let d : Fin 2 := d₀
    let xL : Fin 2 := eHom.app .left
    let yL : Fin 2 := eInv.app .left
    let xR : Fin 2 := eHom.app .right
    let yR : Fin 2 := eInv.app .right
    have hL : xL = d * xL := (fin2_mul_one xL).symm.trans (NatTrans.congr_app hnext .left)
    have hInvL : xL * yL = 1 := NatTrans.congr_app hinv .left
    have hxL : xL = 1 := fin2_eq_one_of_mul_eq_one hInvL
    have hd : d = 1 := by
      rw [hxL, fin2_mul_one] at hL
      exact hL.symm
    have hR : xR * 0 = d * xR := NatTrans.congr_app hnext .right
    have hxR : xR = 0 := by
      rw [hd, fin2_mul_zero, fin2_one_mul] at hR
      exact hR.symm
    have hInvR : xR * yR = 1 := NatTrans.congr_app hinv .right
    rw [hxR, fin2_zero_mul] at hInvR
    exact fin2_one_ne_zero hInvR.symm
  · exact Empty.elim (eHom.app .left)

/-- Without connectedness, a Mealy machine in `(K ⥤ K, ⋙)` with constant state carrier
`(Functor.const K).obj E` and constant output `(Functor.const K).obj O` need not lie in the
essential image of `fMealyToEndofunctorMealy`. -/
theorem exists_not_iso_fMealyToEndofunctorMealy_of_const :
    ∃ M : MealyMachine (DisconnectedTwoEndCat ⥤ DisconnectedTwoEndCat)
        (𝟭 DisconnectedTwoEndCat) ((Functor.const DisconnectedTwoEndCat).obj .left),
      Nonempty (M.carrier ≅ (Functor.const DisconnectedTwoEndCat).obj .left) ∧
        ∀ M₀ : FMealyMachine (𝟭 DisconnectedTwoEndCat) .left,
          ¬ Nonempty ((fMealyToEndofunctorMealy DisconnectedTwoEndCat
            (𝟭 DisconnectedTwoEndCat) .left).obj M₀ ≅ M) := by
  refine ⟨⟨(Functor.const DisconnectedTwoEndCat).obj .left,
    disconnectedCounterexampleNext, disconnectedCounterexampleMealyOut⟩,
    ⟨Iso.refl _⟩, fun M₀ ⟨e⟩ ↦ ?_⟩
  exact disconnected_no_machine_iso M₀.carrier M₀.next e.hom.hom e.inv.hom
    (congrArg MealyMachine.Hom.hom e.hom_inv_id) e.hom.next_comm

/-- Without connectedness, a Moore machine in `(K ⥤ K, ⋙)` with constant state carrier
`(Functor.const K).obj E` and constant output `(Functor.const K).obj O` need not lie in the
essential image of `fMooreToEndofunctorMoore`. -/
theorem exists_not_iso_fMooreToEndofunctorMoore_of_const :
    ∃ M : MooreMachine (DisconnectedTwoEndCat ⥤ DisconnectedTwoEndCat)
        (𝟭 DisconnectedTwoEndCat) ((Functor.const DisconnectedTwoEndCat).obj .left),
      Nonempty (M.carrier ≅ (Functor.const DisconnectedTwoEndCat).obj .left) ∧
        ∀ M₀ : FMooreMachine (𝟭 DisconnectedTwoEndCat) .left,
          ¬ Nonempty ((fMooreToEndofunctorMoore DisconnectedTwoEndCat
            (𝟭 DisconnectedTwoEndCat) .left).obj M₀ ≅ M) := by
  refine ⟨⟨(Functor.const DisconnectedTwoEndCat).obj .left,
    disconnectedCounterexampleNext, disconnectedCounterexampleMooreOut⟩,
    ⟨Iso.refl _⟩, fun M₀ ⟨e⟩ ↦ ?_⟩
  exact disconnected_no_machine_iso M₀.carrier M₀.next e.hom.hom e.inv.hom
    (congrArg MooreMachine.Hom.hom e.hom_inv_id) e.hom.next_comm

end DisconnectedCounterexample

end EndofunctorEmbedding

end Interdefinability

end Papers.arxiv_2303_03867
