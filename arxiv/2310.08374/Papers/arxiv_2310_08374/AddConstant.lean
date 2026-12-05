module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v1), https://arxiv.org/abs/2310.08374v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Doctrine

/-!
# Adding a Constant to a Doctrine

This module formalizes the construction of adding a constant of sort `X` to a Lawvere doctrine
`P : Cᵒᵖ ⥤ PartOrd`, together with its universal property and preservation of all additional
doctrine structures, following Section 2 of Francesca Guffanti, "Rich doctrines and Henkin's
Theorem" (`arXiv:2310.08374v1`).

Given a doctrine `P` and an object `X : P.C`, the Kleisli category `AddConstCat P X` of the
reader comonad `X ⨯ -` inherits finite products and carries a new constant
`addConstNewConst P X : ⊤_ (AddConstCat P X) ⟶ ⟨X⟩`. The doctrine `addConst P X` assigns fiber
`P.fiber (X ⨯ A.obj)` to `A` with reindexing `P.reindex (prod.lift prod.fst f)` along
`f : X ⨯ A.obj ⟶ B.obj`, equipped with the canonical doctrine morphism
`addConstHom P X : Doctrine.Hom P (addConst P X)`.

## Main declarations

- `AddConstCat`: Kleisli category of the reader comonad `X ⨯ -` on `P.C`, with `Category` and
  `HasFiniteProducts` instances, canonical product/terminal isomorphisms (`addConstProdIso`,
  `addConstTerminalIso`, `addConstProdBaseIso`), and the new constant `addConstNewConst`.
- `addConst`, `addConstHom`: the extended doctrine `P_X` and canonical morphism
  `(F_X, 𝔣_X) : P → P_X`.
- `addConstDesc`, `addConstHom_comp_addConstDesc`, `addConstDesc_map_newConst`,
  `addConstDesc_eq`, `addConstDesc_existsUnique`, `addConstDesc_unique`, `addConstDesc_unique_iso`:
  the universal property of adding a constant (strict and 2-categorical uniqueness).
- Structural preservation instances and morphism theorems for `IsPrimary`, `HasBot`, `IsBounded`,
  `HasFiniteJoins`, `IsImplicative`, `IsHeyting`, `IsBoolean`, `IsElementary`, `IsExistential`,
  and `IsUniversal`, together with explicit fiberwise operation formulas for `addConst P X`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

/-! ### Kleisli category `AddConstCat P X` of the reader comonad `X ⨯ -` -/

/-- An object of the Kleisli category `C_X` of the reader comonad `X ⨯ -` on `P.C`. -/
@[ext]
structure AddConstCat (P : Doctrine.{u, v, w}) (X : P.C) : Type u where
  /-- The underlying object in `P.C`. -/
  obj : P.C

namespace AddConstCat

variable {P : Doctrine.{u, v, w}} {X : P.C}

/-- Category structure on `AddConstCat P X`, where morphisms `A ⟶ B` are morphisms
`X ⨯ A.obj ⟶ B.obj` in `P.C`. -/
instance instCategory (P : Doctrine.{u, v, w}) (X : P.C) :
    Category.{v} (AddConstCat P X) where
  Hom A B := (X ⨯ A.obj) ⟶ B.obj
  id A := prod.snd
  comp {A B C} f g := prod.lift prod.fst f ≫ g
  id_comp {A B} f := by
    have h : prod.lift (prod.fst : X ⨯ A.obj ⟶ X) (prod.snd : X ⨯ A.obj ⟶ A.obj) =
        𝟙 (X ⨯ A.obj) := by
      apply prod.hom_ext <;> simp
    rw [h, Category.id_comp]
  comp_id {A B} f := by simp
  assoc {A B C D} f g h := by
    rw [← Category.assoc]
    congr 1
    apply prod.hom_ext <;> simp

/-- View a morphism `A ⟶ B` in `AddConstCat P X` as a morphism `X ⨯ A.obj ⟶ B.obj` in `P.C`. -/
abbrev toBase {A B : AddConstCat P X} (f : A ⟶ B) : (X ⨯ A.obj) ⟶ B.obj := f

/-- View a morphism `X ⨯ A.obj ⟶ B.obj` in `P.C` as a morphism `A ⟶ B` in `AddConstCat P X`. -/
abbrev fromBase {A B : AddConstCat P X} (f : (X ⨯ A.obj) ⟶ B.obj) : A ⟶ B := f

/-- Identity morphism in `AddConstCat P X` expressed in `P.C`. -/
theorem id_toBase (A : AddConstCat P X) :
    toBase (𝟙 A) = (prod.snd : X ⨯ A.obj ⟶ A.obj) := rfl

/-- Composition in `AddConstCat P X` expressed in `P.C`. -/
theorem comp_toBase {A B C : AddConstCat P X} (f : A ⟶ B) (g : B ⟶ C) :
    toBase (f ≫ g) = prod.lift prod.fst (toBase f) ≫ toBase g := rfl

/-- Embed a morphism `f : A.obj ⟶ B.obj` of `P.C` into `AddConstCat P X` via `prod.snd ≫ f`. -/
@[expose] def ofHom {A B : AddConstCat P X} (f : A.obj ⟶ B.obj) : A ⟶ B :=
  fromBase (prod.snd ≫ f)

theorem ofHom_toBase {A B : AddConstCat P X} (f : A.obj ⟶ B.obj) :
    toBase (ofHom (P := P) (X := X) (A := A) (B := B) f) = prod.snd ≫ f := rfl

@[simp] theorem ofHom_id (A : AddConstCat P X) :
    ofHom (P := P) (X := X) (A := A) (B := A) (𝟙 A.obj) = 𝟙 A :=
  Category.comp_id (prod.snd : X ⨯ A.obj ⟶ A.obj)

@[simp] theorem ofHom_comp {A B C : AddConstCat P X} (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) :
    ofHom (P := P) (X := X) (A := A) (B := C) (f ≫ g) =
      ofHom (P := P) (X := X) (A := A) (B := B) f ≫
        ofHom (P := P) (X := X) (A := B) (B := C) g := by
  change (prod.snd : X ⨯ A.obj ⟶ A.obj) ≫ (f ≫ g) =
    prod.lift prod.fst ((prod.snd : X ⨯ A.obj ⟶ A.obj) ≫ f) ≫
      ((prod.snd : X ⨯ B.obj ⟶ B.obj) ≫ g)
  rw [← Category.assoc (prod.lift _ _), prod.lift_snd, Category.assoc]

@[simp] theorem comp_ofHom_toBase {A B C : AddConstCat P X} (f : A ⟶ B) (g : B.obj ⟶ C.obj) :
    toBase (f ≫ ofHom (P := P) (X := X) (A := B) (B := C) g) = toBase f ≫ g := by
  rw [comp_toBase, ofHom_toBase, ← Category.assoc, prod.lift_snd]

/-- Any isomorphism `A ≅ B` in `AddConstCat P X` induces an isomorphism
`X ⨯ A.obj ≅ X ⨯ B.obj` in `P.C`. -/
@[expose] def isoToBaseProdIso {A B : AddConstCat P X} (e : A ≅ B) :
    (X ⨯ A.obj) ≅ (X ⨯ B.obj) where
  hom := prod.lift prod.fst (toBase e.hom)
  inv := prod.lift prod.fst (toBase e.inv)
  hom_inv_id := by
    have he : prod.lift (prod.fst : X ⨯ A.obj ⟶ X) (toBase e.hom) ≫ toBase e.inv = prod.snd :=
      e.hom_inv_id
    apply prod.hom_ext
    · simp
    · simpa [Category.assoc] using he
  inv_hom_id := by
    have he : prod.lift (prod.fst : X ⨯ B.obj ⟶ X) (toBase e.inv) ≫ toBase e.hom = prod.snd :=
      e.inv_hom_id
    apply prod.hom_ext
    · simp
    · simpa [Category.assoc] using he

@[simp] theorem isoToBaseProdIso_hom {A B : AddConstCat P X} (e : A ≅ B) :
    (isoToBaseProdIso e).hom = prod.lift prod.fst (toBase e.hom) := rfl

@[simp] theorem isoToBaseProdIso_inv {A B : AddConstCat P X} (e : A ≅ B) :
    (isoToBaseProdIso e).inv = prod.lift prod.fst (toBase e.inv) := rfl

/-- The object `⟨⊤_ P.C⟩` is terminal in `AddConstCat P X`. -/
def isTerminalTop (P : Doctrine.{u, v, w}) (X : P.C) :
    IsTerminal (⟨⊤_ P.C⟩ : AddConstCat P X) :=
  IsTerminal.ofUniqueHom (fun A ↦ fromBase (terminal.from (X ⨯ A.obj)))
    (fun _ _ ↦ terminal.hom_ext _ _)

/-- The binary fan `⟨A.obj ⨯ B.obj⟩` with projections `ofHom prod.fst` and `ofHom prod.snd`
is a limit cone in `AddConstCat P X`. -/
def binaryFanIsLimit (P : Doctrine.{u, v, w}) (X : P.C) (A B : AddConstCat P X) :
    IsLimit (BinaryFan.mk
      (P := (⟨A.obj ⨯ B.obj⟩ : AddConstCat P X))
      (ofHom (P := P) (X := X) (A := ⟨A.obj ⨯ B.obj⟩) (B := A) prod.fst)
      (ofHom (P := P) (X := X) (A := ⟨A.obj ⨯ B.obj⟩) (B := B) prod.snd)) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ fromBase (A := T) (B := ⟨A.obj ⨯ B.obj⟩) (prod.lift (toBase f) (toBase g)))
    (fun f g ↦ by
      change toBase (fromBase (prod.lift (toBase f) (toBase g)) ≫
        ofHom (A := ⟨A.obj ⨯ B.obj⟩) (B := A) prod.fst) = toBase f
      rw [comp_ofHom_toBase, prod.lift_fst])
    (fun f g ↦ by
      change toBase (fromBase (prod.lift (toBase f) (toBase g)) ≫
        ofHom (A := ⟨A.obj ⨯ B.obj⟩) (B := B) prod.snd) = toBase g
      rw [comp_ofHom_toBase, prod.lift_snd])
    (fun f g m hm₁ hm₂ ↦ by
      have h1 : toBase m ≫ (prod.fst : A.obj ⨯ B.obj ⟶ A.obj) = toBase f := by
        simpa using congrArg toBase hm₁
      have h2 : toBase m ≫ (prod.snd : A.obj ⨯ B.obj ⟶ B.obj) = toBase g := by
        simpa using congrArg toBase hm₂
      apply prod.hom_ext
      · simpa using h1
      · simpa using h2)

/-- Terminal object instance on the Kleisli category `AddConstCat P X`. -/
instance instHasTerminal (P : Doctrine.{u, v, w}) (X : P.C) :
    HasTerminal (AddConstCat P X) :=
  (isTerminalTop P X).hasTerminal

/-- Binary products instance on the Kleisli category `AddConstCat P X`. -/
instance instHasBinaryProducts (P : Doctrine.{u, v, w}) (X : P.C) :
    HasBinaryProducts (AddConstCat P X) :=
  ⟨fun F ↦
    let A := F.obj ⟨WalkingPair.left⟩
    let B := F.obj ⟨WalkingPair.right⟩
    have : HasBinaryProduct A B := HasLimit.mk ⟨_, binaryFanIsLimit P X A B⟩
    hasLimit_of_iso (diagramIsoPair F).symm⟩

/-- Finite products instance on the Kleisli category `AddConstCat P X`. -/
instance instHasFiniteProducts (P : Doctrine.{u, v, w}) (X : P.C) :
    HasFiniteProducts (AddConstCat P X) :=
  hasFiniteProducts_of_has_binary_and_terminal

end AddConstCat

section ProductsAndNewConst

variable (P : Doctrine.{u, v, w}) (X : P.C)

/-- Canonical isomorphism `(⊤_ (AddConstCat P X)) ≅ ⟨⊤_ P.C⟩` in `AddConstCat P X`. -/
def addConstTerminalIso : (⊤_ (AddConstCat P X)) ≅ ⟨⊤_ P.C⟩ :=
  terminalIsoIsTerminal (AddConstCat.isTerminalTop P X)

/-- Canonical isomorphism `(A ⨯ B) ≅ ⟨A.obj ⨯ B.obj⟩` in `AddConstCat P X`. -/
def addConstProdIso (A B : AddConstCat P X) : (A ⨯ B) ≅ ⟨A.obj ⨯ B.obj⟩ :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (AddConstCat.binaryFanIsLimit P X A B)

@[simp] theorem addConstProdIso_hom_fst (A B : AddConstCat P X) :
    AddConstCat.toBase (addConstProdIso P X A B).hom ≫ (prod.fst : A.obj ⨯ B.obj ⟶ A.obj) =
      AddConstCat.toBase (prod.fst : A ⨯ B ⟶ A) := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
    (AddConstCat.binaryFanIsLimit P X A B) ⟨WalkingPair.left⟩
  have h' : (addConstProdIso P X A B).hom ≫
      AddConstCat.ofHom (P := P) (X := X) (A := ⟨A.obj ⨯ B.obj⟩) (B := A) prod.fst =
      (prod.fst : A ⨯ B ⟶ A) := h
  simpa using congrArg AddConstCat.toBase h'

@[simp] theorem addConstProdIso_hom_snd (A B : AddConstCat P X) :
    AddConstCat.toBase (addConstProdIso P X A B).hom ≫ (prod.snd : A.obj ⨯ B.obj ⟶ B.obj) =
      AddConstCat.toBase (prod.snd : A ⨯ B ⟶ B) := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
    (AddConstCat.binaryFanIsLimit P X A B) ⟨WalkingPair.right⟩
  have h' : (addConstProdIso P X A B).hom ≫
      AddConstCat.ofHom (P := P) (X := X) (A := ⟨A.obj ⨯ B.obj⟩) (B := B) prod.snd =
      (prod.snd : A ⨯ B ⟶ B) := h
  simpa using congrArg AddConstCat.toBase h'

theorem addConstProdIso_hom_eq (A B : AddConstCat P X) :
    AddConstCat.toBase (addConstProdIso P X A B).hom =
      prod.lift (AddConstCat.toBase (prod.fst : A ⨯ B ⟶ A))
        (AddConstCat.toBase (prod.snd : A ⨯ B ⟶ B)) := by
  apply prod.hom_ext <;> simp

@[simp] theorem addConstProdIso_inv_fst (A B : AddConstCat P X) :
    (addConstProdIso P X A B).inv ≫ (prod.fst : A ⨯ B ⟶ A) =
      AddConstCat.ofHom (P := P) (X := X) (A := ⟨A.obj ⨯ B.obj⟩) (B := A) prod.fst := by
  have h := IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (AddConstCat.binaryFanIsLimit P X A B) ⟨WalkingPair.left⟩
  exact h

@[simp] theorem addConstProdIso_inv_snd (A B : AddConstCat P X) :
    (addConstProdIso P X A B).inv ≫ (prod.snd : A ⨯ B ⟶ B) =
      AddConstCat.ofHom (P := P) (X := X) (A := ⟨A.obj ⨯ B.obj⟩) (B := B) prod.snd := by
  have h := IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (AddConstCat.binaryFanIsLimit P X A B) ⟨WalkingPair.right⟩
  exact h

@[simp] theorem addConstProd_lift_comp_iso_hom {Z A B : AddConstCat P X}
    (f : Z ⟶ A) (g : Z ⟶ B) :
    AddConstCat.toBase (prod.lift f g ≫ (addConstProdIso P X A B).hom) =
      prod.lift (AddConstCat.toBase f) (AddConstCat.toBase g) := by
  apply prod.hom_ext
  · rw [AddConstCat.comp_toBase, Category.assoc, addConstProdIso_hom_fst, prod.lift_fst]
    exact congrArg AddConstCat.toBase (prod.lift_fst f g)
  · rw [AddConstCat.comp_toBase, Category.assoc, addConstProdIso_hom_snd, prod.lift_snd]
    exact congrArg AddConstCat.toBase (prod.lift_snd f g)

/-- Canonical isomorphism `X ⨯ (A ⨯ B).obj ≅ (X ⨯ A.obj) ⨯ B.obj` in `P.C` relating binary
products in `AddConstCat P X` to products in `P.C`. -/
def addConstProdBaseIso (A B : AddConstCat P X) :
    (X ⨯ (A ⨯ B).obj) ≅ ((X ⨯ A.obj) ⨯ B.obj) :=
  AddConstCat.isoToBaseProdIso (addConstProdIso P X A B) ≪≫ (prod.associator X A.obj B.obj).symm

@[simp] theorem addConstProdBaseIso_hom_fst_fst (A B : AddConstCat P X) :
    (addConstProdBaseIso P X A B).hom ≫ prod.fst ≫ prod.fst = prod.fst := by
  simp [addConstProdBaseIso, prod.associator]

@[simp] theorem addConstProdBaseIso_hom_fst_snd (A B : AddConstCat P X) :
    (addConstProdBaseIso P X A B).hom ≫ prod.fst ≫ prod.snd =
      AddConstCat.toBase (prod.fst : A ⨯ B ⟶ A) := by
  simp [addConstProdBaseIso, prod.associator]

@[simp] theorem addConstProdBaseIso_hom_fst (A B : AddConstCat P X) :
    (addConstProdBaseIso P X A B).hom ≫ prod.fst =
      prod.lift prod.fst (AddConstCat.toBase (prod.fst : A ⨯ B ⟶ A)) := by
  apply prod.hom_ext <;> simp

@[simp] theorem addConstProdBaseIso_hom_snd (A B : AddConstCat P X) :
    (addConstProdBaseIso P X A B).hom ≫ prod.snd =
      AddConstCat.toBase (prod.snd : A ⨯ B ⟶ B) := by
  simp [addConstProdBaseIso, prod.associator]

/-- Naturality of `addConstProdBaseIso` under `prod.map f (𝟙 B)` in `AddConstCat P X`. -/
theorem addConstProdBaseIso_map_id {A A' : AddConstCat P X} (B : AddConstCat P X) (f : A ⟶ A') :
    prod.lift prod.fst (AddConstCat.toBase (prod.map f (𝟙 B))) ≫
        (addConstProdBaseIso P X A' B).hom =
      (addConstProdBaseIso P X A B).hom ≫
        prod.map (prod.lift prod.fst (AddConstCat.toBase f)) (𝟙 B.obj) := by
  apply prod.hom_ext
  · apply prod.hom_ext
    · simp only [Category.assoc, addConstProdBaseIso_hom_fst_fst, prod.lift_fst, prod.map_fst]
    · simp only [Category.assoc, addConstProdBaseIso_hom_fst_snd, prod.map_fst, prod.lift_snd]
      rw [← Category.assoc, addConstProdBaseIso_hom_fst]
      have h : (prod.map f (𝟙 B) : A ⨯ B ⟶ A' ⨯ B) ≫ prod.fst = prod.fst ≫ f :=
        prod.map_fst f (𝟙 B)
      simpa only [AddConstCat.comp_toBase] using congrArg AddConstCat.toBase h
  · simp only [Category.assoc, addConstProdBaseIso_hom_snd, prod.map_snd, Category.comp_id]
    have h : (prod.map f (𝟙 B) : A ⨯ B ⟶ A' ⨯ B) ≫ prod.snd = prod.snd := by simp
    simpa only [AddConstCat.comp_toBase] using congrArg AddConstCat.toBase h

/-- The new constant `id_X : ⊤_{C_X} ⇝ X` added to the base category `AddConstCat P X`. -/
@[expose] def addConstNewConst : (⊤_ (AddConstCat P X)) ⟶ ⟨X⟩ :=
  AddConstCat.fromBase prod.fst

theorem addConstNewConst_toBase :
    AddConstCat.toBase (addConstNewConst P X) = prod.fst := rfl

@[simp] theorem terminal_from_comp_addConstNewConst (A : AddConstCat P X) :
    AddConstCat.toBase (terminal.from A ≫ addConstNewConst P X) = prod.fst := by
  rw [AddConstCat.comp_toBase, addConstNewConst_toBase, prod.lift_fst]

end ProductsAndNewConst

/-! ### The doctrine `addConst P X` and canonical morphism `addConstHom P X` -/

/-- The doctrine `P_X : C_Xᵒᵖ ⥤ PartOrd` obtained by adding a constant of sort `X` to `P`. -/
abbrev addConst (P : Doctrine.{u, v, w}) (X : P.C) : Doctrine.{u, v, w} where
  C := AddConstCat P X
  cat := AddConstCat.instCategory P X
  finProd := AddConstCat.instHasFiniteProducts P X
  P :=
    { obj := fun A ↦ P.fiber (X ⨯ (unop A).obj)
      map := fun {A B} f ↦
        PartOrd.ofHom (P.reindex (prod.lift prod.fst (AddConstCat.toBase f.unop)))
      map_id := fun A ↦ by
        ext α
        change P.reindex (prod.lift prod.fst (prod.snd : X ⨯ (unop A).obj ⟶ (unop A).obj)) α = α
        have h : prod.lift (prod.fst : X ⨯ (unop A).obj ⟶ X) prod.snd =
            𝟙 (X ⨯ (unop A).obj) := by
          apply prod.hom_ext <;> simp
        rw [h, P.reindex_id]
      map_comp := fun {A B C} f g ↦ by
        ext α
        change P.reindex (prod.lift prod.fst (AddConstCat.toBase (g.unop ≫ f.unop))) α =
          P.reindex (prod.lift prod.fst (AddConstCat.toBase g.unop))
            (P.reindex (prod.lift prod.fst (AddConstCat.toBase f.unop)) α)
        rw [← P.reindex_comp]
        have h : prod.lift prod.fst (AddConstCat.toBase (g.unop ≫ f.unop)) =
            prod.lift prod.fst (AddConstCat.toBase g.unop) ≫
              prod.lift prod.fst (AddConstCat.toBase f.unop) := by
          apply prod.hom_ext <;> simp [AddConstCat.comp_toBase]
        rw [h] }

theorem addConst_fiber (P : Doctrine.{u, v, w}) (X : P.C) (A : AddConstCat P X) :
    (addConst P X).fiber A = P.fiber (X ⨯ A.obj) := rfl

@[simp] theorem addConst_reindex (P : Doctrine.{u, v, w}) (X : P.C)
    {A B : AddConstCat P X} (f : A ⟶ B) (α : P.fiber (X ⨯ B.obj)) :
    (addConst P X).reindex f α = P.reindex (prod.lift prod.fst (AddConstCat.toBase f)) α := rfl

/-- The underlying cofree base functor `F_X : P.C ⥤ AddConstCat P X`. -/
abbrev addConstBaseFunctor (P : Doctrine.{u, v, w}) (X : P.C) :
    P.C ⥤ AddConstCat P X where
  obj A := ⟨A⟩
  map {A B} f := AddConstCat.ofHom (P := P) (X := X) (A := ⟨A⟩) (B := ⟨B⟩) f
  map_id A := AddConstCat.ofHom_id ⟨A⟩
  map_comp {A B C} f g := AddConstCat.ofHom_comp (A := ⟨A⟩) (B := ⟨B⟩) (C := ⟨C⟩) f g

theorem prodComparison_addConstBaseFunctor (P : Doctrine.{u, v, w}) (X : P.C) (A B : P.C) :
    prodComparison (addConstBaseFunctor P X) A B = (addConstProdIso P X ⟨A⟩ ⟨B⟩).inv := by
  apply prod.hom_ext
  · rw [prodComparison_fst, addConstProdIso_inv_fst]
  · rw [prodComparison_snd, addConstProdIso_inv_snd]

theorem terminalComparison_addConstBaseFunctor (P : Doctrine.{u, v, w}) (X : P.C) :
    terminalComparison (addConstBaseFunctor P X) = (addConstTerminalIso P X).inv :=
  terminal.hom_ext _ _

/-- The constant-adjunction base functor `addConstBaseFunctor P X` preserves finite products. -/
instance preservesFiniteProducts_addConstBaseFunctor (P : Doctrine.{u, v, w}) (X : P.C) :
    PreservesFiniteProducts (addConstBaseFunctor P X) := by
  have : ∀ {A B : P.C}, IsIso (prodComparison (addConstBaseFunctor P X) A B) := fun {A B} ↦ by
    rw [prodComparison_addConstBaseFunctor]
    exact (addConstProdIso P X ⟨A⟩ ⟨B⟩).isIso_inv
  have : PreservesLimitsOfShape (Discrete WalkingPair) (addConstBaseFunctor P X) :=
    preservesBinaryProducts_of_isIso_prodComparison (addConstBaseFunctor P X)
  have : IsIso (terminalComparison (addConstBaseFunctor P X)) := by
    rw [terminalComparison_addConstBaseFunctor]
    exact (addConstTerminalIso P X).isIso_inv
  have : PreservesLimit (Functor.empty.{0} P.C) (addConstBaseFunctor P X) :=
    PreservesTerminal.of_iso_comparison (addConstBaseFunctor P X)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (addConstBaseFunctor P X) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (addConstBaseFunctor P X)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal (addConstBaseFunctor P X)

/-- The canonical doctrine morphism `(F_X, 𝔣_X) : P → P_X`. -/
abbrev addConstHom (P : Doctrine.{u, v, w}) (X : P.C) :
    Doctrine.Hom P (addConst P X) where
  base := addConstBaseFunctor P X
  preservesFiniteProducts := preservesFiniteProducts_addConstBaseFunctor P X
  app A := P.reindex prod.snd
  naturality {A B} f α := by
    change P.reindex prod.snd (P.reindex f α) =
      P.reindex (prod.lift prod.fst ((prod.snd : X ⨯ A ⟶ A) ≫ f)) (P.reindex prod.snd α)
    rw [← P.reindex_comp, ← P.reindex_comp]
    congr 1
    simp

theorem addConstHom_base_obj (P : Doctrine.{u, v, w}) (X : P.C) (A : P.C) :
    (addConstHom P X).base.obj A = ⟨A⟩ := rfl

@[simp] theorem addConstHom_base_map (P : Doctrine.{u, v, w}) (X : P.C)
    {A B : P.C} (f : A ⟶ B) :
    AddConstCat.toBase ((addConstHom P X).base.map f) = prod.snd ≫ f := rfl

@[simp] theorem addConstHom_app (P : Doctrine.{u, v, w}) (X : P.C) (A : P.C) (α : P.fiber A) :
    (addConstHom P X).app A α = P.reindex prod.snd α := rfl

@[simp] theorem prodComparison_addConstHom (P : Doctrine.{u, v, w}) (X : P.C) (A B : P.C) :
    prodComparison (addConstHom P X).base A B = (addConstProdIso P X ⟨A⟩ ⟨B⟩).inv :=
  prodComparison_addConstBaseFunctor P X A B

@[simp] theorem inv_prodComparison_addConstHom (P : Doctrine.{u, v, w}) (X : P.C) (A B : P.C) :
    inv (prodComparison (addConstHom P X).base A B) = (addConstProdIso P X ⟨A⟩ ⟨B⟩).hom := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [prodComparison_addConstHom]
  exact (addConstProdIso P X ⟨A⟩ ⟨B⟩).inv_hom_id

@[simp] theorem terminalComparison_addConstHom (P : Doctrine.{u, v, w}) (X : P.C) :
    terminalComparison (addConstHom P X).base = (addConstTerminalIso P X).inv :=
  terminalComparison_addConstBaseFunctor P X

/-! ### Universal property — Theorem `coroll:const` -/

section UniversalProperty

variable {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}

/-- Substitution of a constant `c : ⊤_ R.C ⟶ φ.base.obj X` into the first coordinate of
`φ.base.obj (X ⨯ A)`. -/
@[expose] def addConstSubst (X : P.C) (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X)
    (A : P.C) : φ.base.obj A ⟶ φ.base.obj (X ⨯ A) :=
  prod.lift (terminal.from (φ.base.obj A) ≫ c) (𝟙 (φ.base.obj A)) ≫
    inv (prodComparison φ.base X A)

theorem addConstSubst_def (X : P.C) (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X)
    (A : P.C) :
    addConstSubst X φ c A =
      prod.lift (terminal.from (φ.base.obj A) ≫ c) (𝟙 (φ.base.obj A)) ≫
        inv (prodComparison φ.base X A) := rfl

@[simp] theorem addConstSubst_comp_map_fst (X : P.C) (φ : Doctrine.Hom P R)
    (c : ⊤_ R.C ⟶ φ.base.obj X) (A : P.C) :
    addConstSubst X φ c A ≫ φ.base.map prod.fst = terminal.from (φ.base.obj A) ≫ c := by
  rw [addConstSubst_def, Category.assoc, inv_prodComparison_map_fst, prod.lift_fst]

@[simp] theorem addConstSubst_comp_map_snd (X : P.C) (φ : Doctrine.Hom P R)
    (c : ⊤_ R.C ⟶ φ.base.obj X) (A : P.C) :
    addConstSubst X φ c A ≫ φ.base.map prod.snd = 𝟙 (φ.base.obj A) := by
  rw [addConstSubst_def, Category.assoc, inv_prodComparison_map_snd, prod.lift_snd]

private lemma addConstSubst_unique (X : P.C) (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X)
    {Z : R.C} {A : P.C} (u : Z ⟶ φ.base.obj A) (h : Z ⟶ φ.base.obj (X ⨯ A))
    (hfst : h ≫ φ.base.map prod.fst = terminal.from Z ≫ c)
    (hsnd : h ≫ φ.base.map prod.snd = u) :
    h = u ≫ addConstSubst X φ c A := by
  rw [← cancel_mono (prodComparison φ.base X A)]
  apply prod.hom_ext
  · rw [Category.assoc, prodComparison_fst, hfst, Category.assoc, Category.assoc,
      prodComparison_fst, addConstSubst_comp_map_fst, ← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  · rw [Category.assoc, prodComparison_snd, hsnd, Category.assoc, Category.assoc,
      prodComparison_snd, addConstSubst_comp_map_snd, Category.comp_id]

theorem addConstSubst_comp_map_lift (X : P.C) (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X)
    {A B : P.C} (f : X ⨯ A ⟶ B) :
    addConstSubst X φ c A ≫ φ.base.map f ≫ addConstSubst X φ c B =
      addConstSubst X φ c A ≫ φ.base.map (prod.lift prod.fst f) := by
  symm
  rw [← Category.assoc]
  apply addConstSubst_unique X φ c (addConstSubst X φ c A ≫ φ.base.map f)
  · rw [Category.assoc, ← φ.base.map_comp, prod.lift_fst, addConstSubst_comp_map_fst]
  · rw [Category.assoc, ← φ.base.map_comp, prod.lift_snd]

/-- The underlying base functor `G' : AddConstCat P X ⥤ R.C` of the universal factorization. -/
abbrev addConstDescFunctor (X : P.C) (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X) :
    AddConstCat P X ⥤ R.C where
  obj A := φ.base.obj A.obj
  map {A B} f := addConstSubst X φ c A.obj ≫ φ.base.map (AddConstCat.toBase f)
  map_id A := addConstSubst_comp_map_snd X φ c A.obj
  map_comp {A B C} f g := by
    change addConstSubst X φ c A.obj ≫
        φ.base.map (prod.lift prod.fst (AddConstCat.toBase f) ≫ AddConstCat.toBase g) =
      (addConstSubst X φ c A.obj ≫ φ.base.map (AddConstCat.toBase f)) ≫
        addConstSubst X φ c B.obj ≫ φ.base.map (AddConstCat.toBase g)
    rw [φ.base.map_comp, ← Category.assoc, ← addConstSubst_comp_map_lift]
    simp only [Category.assoc]

private lemma addConstDescFunctor_map_ofHom (X : P.C) (φ : Doctrine.Hom P R)
    (c : ⊤_ R.C ⟶ φ.base.obj X) {A B : AddConstCat P X} (g : A.obj ⟶ B.obj) :
    (addConstDescFunctor X φ c).map
        (AddConstCat.ofHom (P := P) (X := X) (A := A) (B := B) g) =
      φ.base.map g := by
  change addConstSubst X φ c A.obj ≫ φ.base.map (prod.snd ≫ g) = φ.base.map g
  rw [φ.base.map_comp, ← Category.assoc, addConstSubst_comp_map_snd, Category.id_comp]

theorem prodComparison_addConstDescFunctor (X : P.C) (φ : Doctrine.Hom P R)
    (c : ⊤_ R.C ⟶ φ.base.obj X) (A B : AddConstCat P X) :
    prodComparison (addConstDescFunctor X φ c) A B =
      (addConstDescFunctor X φ c).map (addConstProdIso P X A B).hom ≫
        prodComparison φ.base A.obj B.obj := by
  apply prod.hom_ext
  · rw [prodComparison_fst, Category.assoc, prodComparison_fst,
      ← addConstDescFunctor_map_ofHom X φ c (A := ⟨A.obj ⨯ B.obj⟩) (B := A),
      ← (addConstDescFunctor X φ c).map_comp]
    congr 1
    symm
    exact (AddConstCat.comp_ofHom_toBase _ _).trans (addConstProdIso_hom_fst P X A B)
  · rw [prodComparison_snd, Category.assoc, prodComparison_snd,
      ← addConstDescFunctor_map_ofHom X φ c (A := ⟨A.obj ⨯ B.obj⟩) (B := B),
      ← (addConstDescFunctor X φ c).map_comp]
    congr 1
    symm
    exact (AddConstCat.comp_ofHom_toBase _ _).trans (addConstProdIso_hom_snd P X A B)

/-- The mediating Kleisli base functor `addConstDescFunctor X φ c` preserves finite products. -/
instance preservesFiniteProducts_addConstDescFunctor (X : P.C) (φ : Doctrine.Hom P R)
    (c : ⊤_ R.C ⟶ φ.base.obj X) :
    PreservesFiniteProducts (addConstDescFunctor X φ c) := by
  have : ∀ {A B : AddConstCat P X},
      IsIso (prodComparison (addConstDescFunctor X φ c) A B) := fun {A B} ↦ by
    rw [prodComparison_addConstDescFunctor]
    have : IsIso ((addConstDescFunctor X φ c).map (addConstProdIso P X A B).hom) :=
      Functor.map_isIso _ _
    exact IsIso.comp_isIso
  have : PreservesLimitsOfShape (Discrete WalkingPair) (addConstDescFunctor X φ c) :=
    preservesBinaryProducts_of_isIso_prodComparison (addConstDescFunctor X φ c)
  let eTerm : (addConstDescFunctor X φ c).obj (⊤_ (AddConstCat P X)) ≅ ⊤_ R.C :=
    (addConstDescFunctor X φ c).mapIso (addConstTerminalIso P X) ≪≫
      PreservesTerminal.iso φ.base
  have : PreservesLimit (Functor.empty.{0} (AddConstCat P X)) (addConstDescFunctor X φ c) :=
    preservesTerminal_of_iso (addConstDescFunctor X φ c) eTerm
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (addConstDescFunctor X φ c) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (addConstDescFunctor X φ c)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal (addConstDescFunctor X φ c)

end UniversalProperty

/-- The universal doctrine morphism `(G', 𝔤') : P_X → R` induced by `φ : P → R` and a constant
`c : ⊤_ R.C ⟶ φ.base.obj X`. -/
abbrev addConstDesc (P : Doctrine.{u, v, w}) (X : P.C)
    {R : Doctrine.{u', v', w'}} (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X) :
    Doctrine.Hom (addConst P X) R where
  base := addConstDescFunctor X φ c
  preservesFiniteProducts := preservesFiniteProducts_addConstDescFunctor X φ c
  app A := (R.reindex (addConstSubst X φ c A.obj)).comp (φ.app (X ⨯ A.obj))
  naturality {A B} f α := by
    change R.reindex (addConstSubst X φ c A.obj)
        (φ.app (X ⨯ A.obj) (P.reindex (prod.lift prod.fst (AddConstCat.toBase f)) α)) =
      R.reindex (addConstSubst X φ c A.obj ≫ φ.base.map (AddConstCat.toBase f))
        (R.reindex (addConstSubst X φ c B.obj) (φ.app (X ⨯ B.obj) α))
    rw [φ.app_reindex, ← R.reindex_comp, ← R.reindex_comp, Category.assoc,
      addConstSubst_comp_map_lift]

section UniversalPropertyTheorems

variable (P : Doctrine.{u, v, w}) (X : P.C) {R : Doctrine.{u', v', w'}}
  (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X)

theorem addConstDesc_base_obj (A : AddConstCat P X) :
    (addConstDesc P X φ c).base.obj A = φ.base.obj A.obj := rfl

@[simp] theorem addConstDesc_base_map {A B : AddConstCat P X} (f : A ⟶ B) :
    (addConstDesc P X φ c).base.map f =
      addConstSubst X φ c A.obj ≫ φ.base.map (AddConstCat.toBase f) := rfl

@[simp] theorem addConstDesc_app (A : AddConstCat P X) (α : P.fiber (X ⨯ A.obj)) :
    (addConstDesc P X φ c).app A α =
      R.reindex (addConstSubst X φ c A.obj) (φ.app (X ⨯ A.obj) α) := rfl

theorem prodComparison_addConstDesc (A B : AddConstCat P X) :
    prodComparison (addConstDesc P X φ c).base A B =
      (addConstDesc P X φ c).base.map (addConstProdIso P X A B).hom ≫
        prodComparison φ.base A.obj B.obj :=
  prodComparison_addConstDescFunctor X φ c A B

private lemma doctrineHom_ext_of_base_eq {P₁ : Doctrine.{u, v, w}} {R₁ : Doctrine.{u', v', w'}}
    {ξ₁ ξ₂ : Doctrine.Hom P₁ R₁} (hbase : ξ₁.base = ξ₂.base) (happ : HEq ξ₁.app ξ₂.app) :
    ξ₁ = ξ₂ := by
  cases ξ₁; cases ξ₂; cases hbase; cases happ; rfl

private lemma eqToIso_hom_natTrans_app {P₁ : Doctrine.{u, v, w}} {R₁ : Doctrine.{u', v', w'}}
    {ξ₁ ξ₂ : Doctrine.Hom P₁ R₁} (h : ξ₁ = ξ₂) (A : P₁.C) :
    (eqToIso h).hom.natTrans.app A = eqToHom (congrArg (fun ξ ↦ ξ.base.obj A) h) := by
  cases h; rfl

/-- Factorization of `φ` through `addConstHom P X` and `addConstDesc P X φ c`. -/
@[simp] theorem addConstHom_comp_addConstDesc :
    (addConstHom P X).comp (addConstDesc P X φ c) = φ := by
  apply doctrineHom_ext_of_base_eq
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B g ↦ ?_)
    change addConstSubst X φ c A ≫ φ.base.map (prod.snd ≫ g) = 𝟙 _ ≫ φ.base.map g ≫ 𝟙 _
    rw [φ.base.map_comp, ← Category.assoc, addConstSubst_comp_map_snd, Category.id_comp,
      Category.id_comp, Category.comp_id]
  · refine heq_of_eq (funext fun A ↦ ?_)
    ext α
    change R.reindex (addConstSubst X φ c A) (φ.app (X ⨯ A) (P.reindex prod.snd α)) = φ.app A α
    rw [φ.app_reindex, ← R.reindex_comp, addConstSubst_comp_map_snd, R.reindex_id]

/-- `addConstDesc P X φ c` sends the new constant `addConstNewConst P X` to `c` (up to the
canonical terminal comparison isomorphism). -/
@[simp] theorem addConstDesc_map_newConst :
    (addConstDesc P X φ c).base.map (addConstNewConst P X) =
      terminalComparison (addConstDesc P X φ c).base ≫ c := by
  change addConstSubst X φ c (⊤_ (AddConstCat P X)).obj ≫ φ.base.map prod.fst = _
  rw [addConstSubst_comp_map_fst]
  rfl

/-- Equivalent form of `addConstDesc_map_newConst` using the inverse terminal comparison
isomorphism. -/
theorem inv_terminalComparison_comp_addConstDesc_map_newConst :
    inv (terminalComparison (addConstDesc P X φ c).base) ≫
        (addConstDesc P X φ c).base.map (addConstNewConst P X) = c := by
  rw [addConstDesc_map_newConst, IsIso.inv_hom_id_assoc]

/-- The canonical Kleisli arrow `A ⟶ ⟨X ⨯ A.obj⟩` corresponding to `𝟙 (X ⨯ A.obj)`. -/
private def kleisliUnit (A : AddConstCat P X) : A ⟶ ⟨X ⨯ A.obj⟩ :=
  AddConstCat.fromBase (𝟙 (X ⨯ A.obj))

private lemma kleisliUnit_comp_base_map {A B : AddConstCat P X} (f : A ⟶ B) :
    kleisliUnit P X A ≫ (addConstHom P X).base.map (AddConstCat.toBase f) = f := by
  change prod.lift prod.fst (𝟙 (X ⨯ A.obj)) ≫ (prod.snd ≫ AddConstCat.toBase f) =
    AddConstCat.toBase f
  rw [← Category.assoc, prod.lift_snd, Category.id_comp]

private lemma kleisliUnit_comp_fst (A : AddConstCat P X) :
    kleisliUnit P X A ≫ (addConstHom P X).base.map (prod.fst : X ⨯ A.obj ⟶ X) =
      terminal.from A ≫ addConstNewConst P X := by
  have h1 := kleisliUnit_comp_base_map P X
    (AddConstCat.fromBase (A := A) (B := ⟨X⟩) (prod.fst : X ⨯ A.obj ⟶ X))
  have h2 := terminal_from_comp_addConstNewConst P X A
  exact h1.trans h2.symm

private lemma kleisliUnit_comp_snd (A : AddConstCat P X) :
    kleisliUnit P X A ≫ (addConstHom P X).base.map (prod.snd : X ⨯ A.obj ⟶ A.obj) = 𝟙 A :=
  kleisliUnit_comp_base_map P X (𝟙 A)

private lemma reindex_kleisliUnit_addConstHom (A : AddConstCat P X) (α : P.fiber (X ⨯ A.obj)) :
    (addConst P X).reindex (kleisliUnit P X A) ((addConstHom P X).app (X ⨯ A.obj) α) = α := by
  change P.reindex (prod.lift prod.fst (𝟙 (X ⨯ A.obj))) (P.reindex prod.snd α) = α
  rw [← P.reindex_comp, prod.lift_snd, P.reindex_id]

private lemma map_kleisliUnit_comp_natTrans (ψ : Doctrine.Hom (addConst P X) R)
    (e : (addConstHom P X).comp ψ ⟶ φ)
    (hc : ψ.base.map (addConstNewConst P X) ≫ e.natTrans.app X =
      terminalComparison ψ.base ≫ c)
    (A : AddConstCat P X) :
    ψ.base.map (kleisliUnit P X A) ≫ (e.natTrans.app (X ⨯ A.obj) : ψ.base.obj ⟨X ⨯ A.obj⟩ ⟶ _) =
      (e.natTrans.app A.obj : ψ.base.obj A ⟶ _) ≫ addConstSubst X φ c A.obj := by
  let eApp (B : P.C) : ψ.base.obj ⟨B⟩ ⟶ φ.base.obj B := e.natTrans.app B
  have hnat : ∀ {B₁ B₂ : P.C} (g : B₁ ⟶ B₂),
      ψ.base.map ((addConstHom P X).base.map g) ≫ eApp B₂ = eApp B₁ ≫ φ.base.map g :=
    fun g ↦ e.natTrans.naturality g
  have hc' : ψ.base.map (addConstNewConst P X) ≫ eApp X = terminalComparison ψ.base ≫ c := hc
  change ψ.base.map (kleisliUnit P X A) ≫ eApp (X ⨯ A.obj) =
    eApp A.obj ≫ addConstSubst X φ c A.obj
  apply addConstSubst_unique X φ c (eApp A.obj)
  · rw [Category.assoc, ← hnat (prod.fst : X ⨯ A.obj ⟶ X), ← Category.assoc, ← ψ.base.map_comp,
      kleisliUnit_comp_fst, ψ.base.map_comp, Category.assoc, hc', ← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  · rw [Category.assoc, ← hnat (prod.snd : X ⨯ A.obj ⟶ A.obj), ← Category.assoc,
      ← ψ.base.map_comp, kleisliUnit_comp_snd, ψ.base.map_id, Category.id_comp]

/-- Strict uniqueness of the universal factorization `addConstDesc P X φ c`. -/
theorem addConstDesc_eq (ψ : Doctrine.Hom (addConst P X) R)
    (hcomp : (addConstHom P X).comp ψ = φ)
    (hconst : ψ.base.map (addConstNewConst P X) ≫
        eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
      terminalComparison ψ.base ≫ c) :
    ψ = addConstDesc P X φ c := by
  subst hcomp
  have hconst' : ψ.base.map (addConstNewConst P X) = terminalComparison ψ.base ≫ c := by
    have h := hconst
    change ψ.base.map (addConstNewConst P X) ≫ 𝟙 (ψ.base.obj ⟨X⟩) = _ at h
    rwa [Category.comp_id] at h
  have hunit : ∀ A : AddConstCat P X,
      ψ.base.map (kleisliUnit P X A) =
        addConstSubst X ((addConstHom P X).comp ψ) c A.obj := fun A ↦ by
    have h := map_kleisliUnit_comp_natTrans P X ((addConstHom P X).comp ψ) c ψ
      (𝟙 ((addConstHom P X).comp ψ)) (by
        change ψ.base.map (addConstNewConst P X) ≫ 𝟙 (ψ.base.obj ⟨X⟩) = _
        rw [Category.comp_id]
        exact hconst') A
    change ψ.base.map (kleisliUnit P X A) ≫ 𝟙 (ψ.base.obj ⟨X ⨯ A.obj⟩) =
      𝟙 (((addConstHom P X).comp ψ).base.obj A.obj) ≫
        addConstSubst X ((addConstHom P X).comp ψ) c A.obj at h
    rw [Category.comp_id, Category.id_comp] at h
    exact h
  apply doctrineHom_ext_of_base_eq
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B f ↦ ?_)
    have hf : ψ.base.map f =
        ψ.base.map (kleisliUnit P X A) ≫
          ψ.base.map ((addConstHom P X).base.map (AddConstCat.toBase f)) := by
      rw [← ψ.base.map_comp, kleisliUnit_comp_base_map]
    rw [hf, hunit A]
    change addConstSubst X ((addConstHom P X).comp ψ) c A.obj ≫
        ((addConstHom P X).comp ψ).base.map (AddConstCat.toBase f) =
      𝟙 _ ≫ (addConstSubst X ((addConstHom P X).comp ψ) c A.obj ≫
        ((addConstHom P X).comp ψ).base.map (AddConstCat.toBase f)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · refine heq_of_eq (funext fun A ↦ ?_)
    ext α
    change ψ.app A α =
      R.reindex (addConstSubst X ((addConstHom P X).comp ψ) c A.obj)
        (((addConstHom P X).comp ψ).app (X ⨯ A.obj) α)
    conv_lhs => rw [← reindex_kleisliUnit_addConstHom P X A α]
    rw [ψ.app_reindex, hunit A]
    rfl

/-- Existence and strict uniqueness form of the corresponding result. -/
theorem addConstDesc_existsUnique :
    ∃! ψ : Doctrine.Hom (addConst P X) R,
      ∃ hcomp : (addConstHom P X).comp ψ = φ,
        ψ.base.map (addConstNewConst P X) ≫
            eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
          terminalComparison ψ.base ≫ c := by
  refine ⟨addConstDesc P X φ c, ⟨addConstHom_comp_addConstDesc P X φ c, ?_⟩, ?_⟩
  · change (addConstDesc P X φ c).base.map (addConstNewConst P X) ≫ 𝟙 (φ.base.obj X) = _
    rw [Category.comp_id]
    exact addConstDesc_map_newConst P X φ c
  · rintro ψ ⟨hcomp, hconst⟩
    exact addConstDesc_eq P X φ c ψ hcomp hconst

/-- Full 2-categorical uniqueness up to a unique 2-cell isomorphism:
for any `ψ : Hom (addConst P X) R` and 2-cell isomorphism `e : (addConstHom P X).comp ψ ≅ φ`
compatible with `c`, there exists a unique 2-cell isomorphism `θ : ψ ≅ addConstDesc P X φ c`
whose left whiskering along `addConstHom P X` equals `e.hom`. -/
theorem addConstDesc_unique_iso (ψ : Doctrine.Hom (addConst P X) R)
    (e : (addConstHom P X).comp ψ ≅ φ)
    (hconst : ψ.base.map (addConstNewConst P X) ≫ e.hom.natTrans.app X =
      terminalComparison ψ.base ≫ c) :
    ∃! θ : ψ ≅ addConstDesc P X φ c,
      Doctrine.TwoCell.whiskerLeft (addConstHom P X) θ.hom ≫
        (eqToIso (addConstHom_comp_addConstDesc P X φ c)).hom = e.hom := by
  let eApp (B : P.C) : ψ.base.obj ⟨B⟩ ⟶ φ.base.obj B := e.hom.natTrans.app B
  let eInv (B : P.C) : φ.base.obj B ⟶ ψ.base.obj ⟨B⟩ := e.inv.natTrans.app B
  have hk : ∀ A : AddConstCat P X,
      ψ.base.map (kleisliUnit P X A) ≫ eApp (X ⨯ A.obj) =
        eApp A.obj ≫ addConstSubst X φ c A.obj :=
    map_kleisliUnit_comp_natTrans P X φ c ψ e.hom hconst
  have he_inv_hom : ∀ B : P.C, eInv B ≫ eApp B = 𝟙 (φ.base.obj B) := fun B ↦
    congrArg (fun ξ : Doctrine.TwoCell φ φ ↦ ξ.natTrans.app B) e.inv_hom_id
  have he_hom_inv : ∀ B : P.C, eApp B ≫ eInv B = 𝟙 (ψ.base.obj ⟨B⟩) := fun B ↦
    congrArg (fun ξ : Doctrine.TwoCell _ _ ↦ ξ.natTrans.app B) e.hom_inv_id
  have hnat_hom : ∀ {B₁ B₂ : P.C} (g : B₁ ⟶ B₂),
      ψ.base.map ((addConstHom P X).base.map g) ≫ eApp B₂ = eApp B₁ ≫ φ.base.map g :=
    fun g ↦ e.hom.natTrans.naturality g
  have hnat_inv : ∀ {B₁ B₂ : P.C} (g : B₁ ⟶ B₂),
      φ.base.map g ≫ eInv B₂ = eInv B₁ ≫ ψ.base.map ((addConstHom P X).base.map g) :=
    fun g ↦ e.inv.natTrans.naturality g
  have hk_inv : ∀ A : AddConstCat P X,
      addConstSubst X φ c A.obj ≫ eInv (X ⨯ A.obj) =
        eInv A.obj ≫ ψ.base.map (kleisliUnit P X A) := fun A ↦ by
    calc addConstSubst X φ c A.obj ≫ eInv (X ⨯ A.obj)
        = (eInv A.obj ≫ eApp A.obj) ≫ addConstSubst X φ c A.obj ≫ eInv (X ⨯ A.obj) := by
          rw [he_inv_hom, Category.id_comp]
      _ = eInv A.obj ≫ (eApp A.obj ≫ addConstSubst X φ c A.obj) ≫ eInv (X ⨯ A.obj) := by
          simp only [Category.assoc]
      _ = eInv A.obj ≫ (ψ.base.map (kleisliUnit P X A) ≫ eApp (X ⨯ A.obj)) ≫
            eInv (X ⨯ A.obj) := by rw [← hk A]
      _ = eInv A.obj ≫ ψ.base.map (kleisliUnit P X A) := by
          rw [Category.assoc, he_hom_inv, Category.comp_id]
  let θHom : Doctrine.TwoCell ψ (addConstDesc P X φ c) :=
    { natTrans :=
        { app := fun A ↦ eApp A.obj
          naturality := fun {A B} f ↦ by
            have hf : ψ.base.map f =
                ψ.base.map (kleisliUnit P X A) ≫
                  ψ.base.map ((addConstHom P X).base.map (AddConstCat.toBase f)) := by
              rw [← ψ.base.map_comp, kleisliUnit_comp_base_map]
            rw [hf, Category.assoc, hnat_hom (AddConstCat.toBase f), ← Category.assoc, hk A,
              Category.assoc] }
      le_reindex := fun A α ↦ by
        conv_lhs => rw [← reindex_kleisliUnit_addConstHom P X A α]
        rw [ψ.app_reindex]
        have hle : ψ.app ⟨X ⨯ A.obj⟩ ((addConstHom P X).app (X ⨯ A.obj) α) ≤
            R.reindex (eApp (X ⨯ A.obj)) (φ.app (X ⨯ A.obj) α) :=
          e.hom.le_reindex (X ⨯ A.obj) α
        calc R.reindex (ψ.base.map (kleisliUnit P X A))
              (ψ.app ⟨X ⨯ A.obj⟩ ((addConstHom P X).app (X ⨯ A.obj) α))
            ≤ R.reindex (ψ.base.map (kleisliUnit P X A))
                (R.reindex (eApp (X ⨯ A.obj)) (φ.app (X ⨯ A.obj) α)) :=
              R.reindex_mono _ hle
          _ = R.reindex (ψ.base.map (kleisliUnit P X A) ≫ eApp (X ⨯ A.obj))
                (φ.app (X ⨯ A.obj) α) := (R.reindex_comp _ _ _).symm
          _ = R.reindex (eApp A.obj) ((addConstDesc P X φ c).app A α) := by
              rw [hk A, R.reindex_comp]; rfl }
  let θInv : Doctrine.TwoCell (addConstDesc P X φ c) ψ :=
    { natTrans :=
        { app := fun A ↦ eInv A.obj
          naturality := fun {A B} f ↦ by
            have hf : ψ.base.map f =
                ψ.base.map (kleisliUnit P X A) ≫
                  ψ.base.map ((addConstHom P X).base.map (AddConstCat.toBase f)) := by
              rw [← ψ.base.map_comp, kleisliUnit_comp_base_map]
            change (addConstSubst X φ c A.obj ≫ φ.base.map (AddConstCat.toBase f)) ≫
                eInv B.obj = eInv A.obj ≫ ψ.base.map f
            rw [Category.assoc, hnat_inv (AddConstCat.toBase f), ← Category.assoc, hk_inv A,
              Category.assoc, ← hf] }
      le_reindex := fun A α ↦ by
        change R.reindex (addConstSubst X φ c A.obj) (φ.app (X ⨯ A.obj) α) ≤
          R.reindex (eInv A.obj) (ψ.app A α)
        have hle : φ.app (X ⨯ A.obj) α ≤
            R.reindex (eInv (X ⨯ A.obj))
              (ψ.app ⟨X ⨯ A.obj⟩ ((addConstHom P X).app (X ⨯ A.obj) α)) :=
          e.inv.le_reindex (X ⨯ A.obj) α
        calc R.reindex (addConstSubst X φ c A.obj) (φ.app (X ⨯ A.obj) α)
            ≤ R.reindex (addConstSubst X φ c A.obj)
                (R.reindex (eInv (X ⨯ A.obj))
                  (ψ.app ⟨X ⨯ A.obj⟩ ((addConstHom P X).app (X ⨯ A.obj) α))) :=
              R.reindex_mono _ hle
          _ = R.reindex (addConstSubst X φ c A.obj ≫ eInv (X ⨯ A.obj))
                (ψ.app ⟨X ⨯ A.obj⟩ ((addConstHom P X).app (X ⨯ A.obj) α)) :=
              (R.reindex_comp _ _ _).symm
          _ = R.reindex (eInv A.obj) (ψ.app A α) := by
              rw [hk_inv A, R.reindex_comp, ← ψ.app_reindex, reindex_kleisliUnit_addConstHom] }
  let θ : ψ ≅ addConstDesc P X φ c :=
    { hom := θHom
      inv := θInv
      hom_inv_id := by apply Doctrine.TwoCell.ext; ext A; exact he_hom_inv A.obj
      inv_hom_id := by apply Doctrine.TwoCell.ext; ext A; exact he_inv_hom A.obj }
  have heqApp : ∀ B : P.C,
      (eqToIso (addConstHom_comp_addConstDesc P X φ c)).hom.natTrans.app B = 𝟙 (φ.base.obj B) :=
    fun B ↦ by
      rw [eqToIso_hom_natTrans_app]
      rfl
  refine ⟨θ, ?_, fun θ' hθ' ↦ ?_⟩
  · apply Doctrine.TwoCell.ext
    ext B
    change eApp B ≫ (eqToIso (addConstHom_comp_addConstDesc P X φ c)).hom.natTrans.app B =
      e.hom.natTrans.app B
    rw [heqApp B, Category.comp_id]
  · apply Iso.ext
    apply Doctrine.TwoCell.ext
    ext A
    have h := congrArg (fun ξ : Doctrine.TwoCell ((addConstHom P X).comp ψ) φ ↦
      ξ.natTrans.app A.obj) hθ'
    change θ'.hom.natTrans.app A ≫
      (eqToIso (addConstHom_comp_addConstDesc P X φ c)).hom.natTrans.app A.obj = eApp A.obj at h
    rw [heqApp A.obj, Category.comp_id] at h
    exact h

/-- Uniqueness up to a unique 2-cell isomorphism fixing the strict factorization
`(addConstHom P X).comp ψ = φ`. -/
theorem addConstDesc_unique (ψ : Doctrine.Hom (addConst P X) R)
    (hcomp : (addConstHom P X).comp ψ = φ)
    (hconst : ψ.base.map (addConstNewConst P X) ≫
        eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
      terminalComparison ψ.base ≫ c) :
    ∃! θ : ψ ≅ addConstDesc P X φ c,
      Doctrine.TwoCell.whiskerLeft (addConstHom P X) θ.hom ≫
        (eqToIso (addConstHom_comp_addConstDesc P X φ c)).hom = (eqToIso hcomp).hom :=
  addConstDesc_unique_iso P X φ c ψ (eqToIso hcomp) (by
    rw [eqToIso_hom_natTrans_app]
    exact hconst)

end UniversalPropertyTheorems

/-! ### Preservation of additional structure — Proposition `prop:const` -/

section AdditionalStructure

variable (P : Doctrine.{u, v, w}) (X : P.C) {R : Doctrine.{u', v', w'}}
  (φ : Doctrine.Hom P R) (c : ⊤_ R.C ⟶ φ.base.obj X)

/-! #### Primary structure -/

instance addConst_isPrimary [P.IsPrimary] : (addConst P X).IsPrimary where
  exists_top A := Doctrine.IsPrimary.exists_top (P := P) (X ⨯ A.obj)
  exists_inf A a b := Doctrine.IsPrimary.exists_inf (P := P) (X ⨯ A.obj) a b
  reindex_top f :=
    Doctrine.IsPrimary.reindex_top (P := P) (prod.lift prod.fst (AddConstCat.toBase f))
  reindex_inf f :=
    Doctrine.IsPrimary.reindex_inf (P := P) (prod.lift prod.fst (AddConstCat.toBase f))

@[simp] theorem addConst_top [P.IsPrimary] (A : AddConstCat P X) :
    (addConst P X).top A = P.top (X ⨯ A.obj) :=
  ((addConst P X).eq_top_of_forall_le (fun a ↦ P.le_top a)).symm

@[simp] theorem addConst_inf [P.IsPrimary] (A : AddConstCat P X) (a b : P.fiber (X ⨯ A.obj)) :
    (addConst P X).inf A a b = P.inf (X ⨯ A.obj) a b :=
  ((addConst P X).eq_inf_of_iff (fun _ ↦ P.le_inf_iff)).symm

theorem addConstHom_isPrimary [P.IsPrimary] : (addConstHom P X).IsPrimary where
  map_top A := by simp
  map_inf A a b := by simp

theorem addConstDesc_isPrimary [P.IsPrimary] [R.IsPrimary] (hφ : φ.IsPrimary) :
    (addConstDesc P X φ c).IsPrimary where
  map_top A := by simp [hφ.map_top]
  map_inf A a b := by simp [hφ.map_inf]

/-! #### Bottom elements, boundedness, and finite joins -/

instance addConst_hasBot [P.HasBot] : (addConst P X).HasBot where
  exists_bot A := Doctrine.HasBot.exists_bot (P := P) (X ⨯ A.obj)
  reindex_bot f :=
    Doctrine.HasBot.reindex_bot (P := P) (prod.lift prod.fst (AddConstCat.toBase f))

@[simp] theorem addConst_bot [P.HasBot] (A : AddConstCat P X) :
    (addConst P X).bot A = P.bot (X ⨯ A.obj) :=
  ((addConst P X).eq_bot_of_forall_le (fun a ↦ P.bot_le a)).symm

theorem addConstHom_hasBot [P.HasBot] : (addConstHom P X).HasBot where
  map_bot A := by simp

theorem addConstDesc_hasBot [P.HasBot] [R.HasBot] (hφ : φ.HasBot) :
    (addConstDesc P X φ c).HasBot where
  map_bot A := by simp [hφ.map_bot]

/-- Boundedness of the constant-adjunction doctrine `addConst P X`. -/
instance addConst_isBounded [P.IsBounded] : (addConst P X).IsBounded where
  exists_top A := Doctrine.IsBounded.exists_top (P := P) (X ⨯ A.obj)
  reindex_top f :=
    Doctrine.IsBounded.reindex_top (P := P) (prod.lift prod.fst (AddConstCat.toBase f))

@[simp] theorem addConst_boundedTop [P.IsBounded] (A : AddConstCat P X) :
    (addConst P X).boundedTop A = P.boundedTop (X ⨯ A.obj) :=
  le_antisymm (P.le_boundedTop _) ((addConst P X).le_boundedTop _)

theorem addConstHom_isBounded [P.IsBounded] : (addConstHom P X).IsBounded where
  toHasBot := addConstHom_hasBot P X
  map_top A := by simp

theorem addConstDesc_isBounded [P.IsBounded] [R.IsBounded] (hφ : φ.IsBounded) :
    (addConstDesc P X φ c).IsBounded where
  toHasBot := addConstDesc_hasBot P X φ c hφ.toHasBot
  map_top A := by simp [hφ.map_top]

/-- Finite joins on the constant-adjunction doctrine `addConst P X`. -/
instance addConst_hasFiniteJoins [P.HasFiniteJoins] : (addConst P X).HasFiniteJoins where
  exists_sup A a b := Doctrine.HasFiniteJoins.exists_sup (P := P) (X ⨯ A.obj) a b
  reindex_sup f :=
    Doctrine.HasFiniteJoins.reindex_sup (P := P) (prod.lift prod.fst (AddConstCat.toBase f))

@[simp] theorem addConst_sup [P.HasFiniteJoins] (A : AddConstCat P X) (a b : P.fiber (X ⨯ A.obj)) :
    (addConst P X).sup A a b = P.sup (X ⨯ A.obj) a b :=
  ((addConst P X).eq_sup_of_iff (fun _ ↦ P.sup_le_iff)).symm

theorem addConstHom_hasFiniteJoins [P.HasFiniteJoins] : (addConstHom P X).HasFiniteJoins where
  toHasBot := addConstHom_hasBot P X
  map_sup A a b := by simp

theorem addConstDesc_hasFiniteJoins [P.HasFiniteJoins] [R.HasFiniteJoins]
    (hφ : φ.HasFiniteJoins) : (addConstDesc P X φ c).HasFiniteJoins where
  toHasBot := addConstDesc_hasBot P X φ c hφ.toHasBot
  map_sup A a b := by simp [hφ.map_sup]

/-! #### Implicational, Heyting, and Boolean structures -/

instance addConst_isImplicative [P.IsImplicative] : (addConst P X).IsImplicative where
  exists_imp A a b := by
    simpa [addConst_inf] using Doctrine.IsImplicative.exists_imp (P := P) (X ⨯ A.obj) a b
  reindex_imp f a b c hc x := by
    simpa [addConst_inf] using
      Doctrine.IsImplicative.reindex_imp (P := P) (prod.lift prod.fst (AddConstCat.toBase f)) a b c
        (by simpa [addConst_inf] using hc) x

@[simp] theorem addConst_imp [P.IsImplicative] (A : AddConstCat P X) (a b : P.fiber (X ⨯ A.obj)) :
    (addConst P X).imp A a b = P.imp (X ⨯ A.obj) a b :=
  ((addConst P X).eq_imp_of_iff (fun _ ↦ by
    change _ ≤ P.imp (X ⨯ A.obj) a b ↔ (addConst P X).inf A _ a ≤ b
    rw [addConst_inf, P.le_imp_iff])).symm

@[simp] theorem addConst_neg [P.IsImplicative] [P.HasBot] (A : AddConstCat P X)
    (a : P.fiber (X ⨯ A.obj)) :
    (addConst P X).neg A a = P.neg (X ⨯ A.obj) a := by
  rw [Doctrine.neg_def, Doctrine.neg_def, addConst_imp, addConst_bot]

theorem addConstHom_isImplicative [P.IsImplicative] : (addConstHom P X).IsImplicative where
  toIsPrimary := addConstHom_isPrimary P X
  map_imp A a b := by simp

theorem addConstDesc_isImplicative [P.IsImplicative] [R.IsImplicative]
    (hφ : φ.IsImplicative) : (addConstDesc P X φ c).IsImplicative where
  toIsPrimary := addConstDesc_isPrimary P X φ c hφ.toIsPrimary
  map_imp A a b := by simp [hφ.map_imp]

/-- Heyting structure on the constant-adjunction doctrine `addConst P X`. -/
instance addConst_isHeyting [P.IsHeyting] : (addConst P X).IsHeyting where

theorem addConstHom_isHeyting [P.IsHeyting] : (addConstHom P X).IsHeyting where
  toIsImplicative := addConstHom_isImplicative P X
  toHasFiniteJoins := addConstHom_hasFiniteJoins P X

theorem addConstDesc_isHeyting [P.IsHeyting] [R.IsHeyting] (hφ : φ.IsHeyting) :
    (addConstDesc P X φ c).IsHeyting where
  toIsImplicative := addConstDesc_isImplicative P X φ c hφ.toIsImplicative
  toHasFiniteJoins := addConstDesc_hasFiniteJoins P X φ c hφ.toHasFiniteJoins

/-- Boolean structure on the constant-adjunction doctrine `addConst P X`. -/
instance addConst_isBoolean [P.IsBoolean] : (addConst P X).IsBoolean where
  neg_neg A a := by
    rw [addConst_neg, addConst_neg]
    exact P.neg_neg (X ⨯ A.obj) a

theorem addConstHom_isBoolean [P.IsBoolean] : (addConstHom P X).IsBoolean :=
  addConstHom_isHeyting P X

theorem addConstDesc_isBoolean [P.IsBoolean] [R.IsBoolean] (hφ : φ.IsBoolean) :
    (addConstDesc P X φ c).IsBoolean :=
  addConstDesc_isHeyting P X φ c hφ

/-! #### Elementary structure -/

private lemma addConst_eq_candidate_axioms [P.IsElementary] :
    let δ : ∀ A : AddConstCat P X, (addConst P X).fiber (A ⨯ A) :=
      fun A ↦ P.reindex (AddConstCat.toBase (addConstProdIso P X A A).hom)
        (Doctrine.IsElementary.eq P A.obj)
    (∀ A : AddConstCat P X,
      (addConst P X).top A ≤ (addConst P X).reindex (prod.lift (𝟙 A) (𝟙 A)) (δ A)) ∧
    (∀ (A : AddConstCat P X) (α : (addConst P X).fiber A),
      (addConst P X).inf (A ⨯ A) ((addConst P X).reindex prod.fst α) (δ A) ≤
        (addConst P X).reindex prod.snd α) ∧
    (∀ A B : AddConstCat P X,
      (addConst P X).inf ((A ⨯ B) ⨯ (A ⨯ B))
        ((addConst P X).reindex (prod.map prod.fst prod.fst) (δ A))
        ((addConst P X).reindex (prod.map prod.snd prod.snd) (δ B)) ≤ δ (A ⨯ B)) := by
  intro δ
  refine ⟨?_, ?_, ?_⟩
  · intro A
    rw [addConst_top, addConst_reindex]
    dsimp only [δ]
    rw [← P.reindex_comp]
    have hm : prod.lift prod.fst (AddConstCat.toBase (prod.lift (𝟙 A) (𝟙 A))) ≫
        AddConstCat.toBase (addConstProdIso P X A A).hom =
        prod.snd ≫ prod.lift (𝟙 A.obj) (𝟙 A.obj) := by
      have h1 := addConstProd_lift_comp_iso_hom P X (𝟙 A) (𝟙 A)
      rw [AddConstCat.comp_toBase] at h1
      rw [h1]
      apply prod.hom_ext <;> simp [AddConstCat.id_toBase]
    rw [hm, P.reindex_comp, Doctrine.IsElementary.reindex_diag_eq, P.reindex_top]
  · intro A α
    rw [addConst_inf, addConst_reindex, addConst_reindex]
    dsimp only [δ]
    let p₁ : X ⨯ (A ⨯ A).obj ⟶ X ⨯ A.obj :=
      prod.lift prod.fst (AddConstCat.toBase (prod.fst : A ⨯ A ⟶ A))
    let p₂ : X ⨯ (A ⨯ A).obj ⟶ X ⨯ A.obj :=
      prod.lift prod.fst (AddConstCat.toBase (prod.snd : A ⨯ A ⟶ A))
    let u : X ⨯ (A ⨯ A).obj ⟶ (X ⨯ A.obj) ⨯ (X ⨯ A.obj) := prod.lift p₁ p₂
    have hsub := P.reindex_mono u (Doctrine.IsElementary.reindex_fst_inf_eq_le P (X ⨯ A.obj) α)
    rw [P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp,
      Doctrine.IsElementary.eq_prod_eq P X A.obj, P.reindex_inf,
      ← P.reindex_comp, ← P.reindex_comp] at hsub
    have hu1 : u ≫ prod.fst = p₁ := by simp [u]
    have hu2 : u ≫ prod.snd = p₂ := by simp [u]
    have hu3 : u ≫ prod.map prod.fst prod.fst = prod.fst ≫ prod.lift (𝟙 X) (𝟙 X) := by
      apply prod.hom_ext <;> simp [u, p₁, p₂]
    have hu4 : u ≫ prod.map prod.snd prod.snd =
        AddConstCat.toBase (addConstProdIso P X A A).hom := by
      rw [addConstProdIso_hom_eq]
      apply prod.hom_ext <;> simp [u, p₁, p₂]
    rw [hu1, hu2, hu3, hu4, P.reindex_comp, Doctrine.IsElementary.reindex_diag_eq,
      P.reindex_top, P.top_inf] at hsub
    exact hsub
  · intro A B
    rw [addConst_inf, addConst_reindex, addConst_reindex]
    dsimp only [δ]
    rw [← P.reindex_comp, ← P.reindex_comp]
    let Z : AddConstCat P X := (A ⨯ B) ⨯ (A ⨯ B)
    let p₁ : X ⨯ Z.obj ⟶ X ⨯ (A ⨯ B).obj :=
      prod.lift prod.fst (AddConstCat.toBase (prod.fst : Z ⟶ A ⨯ B))
    let p₂ : X ⨯ Z.obj ⟶ X ⨯ (A ⨯ B).obj :=
      prod.lift prod.fst (AddConstCat.toBase (prod.snd : Z ⟶ A ⨯ B))
    let eAB : (X ⨯ (A ⨯ B).obj) ≅ (X ⨯ (A.obj ⨯ B.obj)) :=
      AddConstCat.isoToBaseProdIso (addConstProdIso P X A B)
    have hcong := Doctrine.IsElementary.eq_le_reindex_map_prod P eAB.inv
    have hre := P.reindex_mono (prod.lift (p₁ ≫ eAB.hom) (p₂ ≫ eAB.hom)) hcong
    rw [← P.reindex_comp] at hre
    have hrhs_map : prod.lift (p₁ ≫ eAB.hom) (p₂ ≫ eAB.hom) ≫ prod.map eAB.inv eAB.inv =
        prod.lift p₁ p₂ := by
      apply prod.hom_ext <;> simp
    rw [hrhs_map, Doctrine.IsElementary.eq_prod_eq P X (A ⨯ B).obj,
      P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp] at hre
    have hr1 : prod.lift p₁ p₂ ≫ prod.map prod.fst prod.fst =
        prod.fst ≫ prod.lift (𝟙 X) (𝟙 X) := by
      apply prod.hom_ext <;> simp [p₁, p₂]
    have hr2 : prod.lift p₁ p₂ ≫ prod.map prod.snd prod.snd =
        AddConstCat.toBase (addConstProdIso P X (A ⨯ B) (A ⨯ B)).hom := by
      rw [addConstProdIso_hom_eq]
      apply prod.hom_ext <;> simp [p₁, p₂]
    rw [hr1, hr2, P.reindex_comp, Doctrine.IsElementary.reindex_diag_eq,
      P.reindex_top, P.top_inf] at hre
    rw [Doctrine.IsElementary.eq_prod_eq P X (A.obj ⨯ B.obj),
      Doctrine.IsElementary.eq_prod_eq P A.obj B.obj,
      P.reindex_inf, P.reindex_inf, P.reindex_inf,
      ← P.reindex_comp, ← P.reindex_comp, ← P.reindex_comp, ← P.reindex_comp] at hre
    have hl1 : prod.lift (p₁ ≫ eAB.hom) (p₂ ≫ eAB.hom) ≫ prod.map prod.fst prod.fst =
        prod.fst ≫ prod.lift (𝟙 X) (𝟙 X) := by
      apply prod.hom_ext <;> simp [p₁, p₂, eAB]
    have hl2 : prod.lift (p₁ ≫ eAB.hom) (p₂ ≫ eAB.hom) ≫
        prod.map prod.snd prod.snd ≫ prod.map prod.fst prod.fst =
        prod.lift prod.fst (AddConstCat.toBase (prod.map prod.fst prod.fst : Z ⟶ A ⨯ A)) ≫
          AddConstCat.toBase (addConstProdIso P X A A).hom := by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.map_fst, addConstProdIso_hom_fst]
        rw [prod.map_fst_assoc, prod.lift_fst_assoc, Category.assoc]
        dsimp only [eAB]
        rw [AddConstCat.isoToBaseProdIso_hom, prod.lift_snd_assoc, addConstProdIso_hom_fst]
        have hf : (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A) : Z ⟶ A ⨯ A) ≫
            prod.fst = (prod.fst : Z ⟶ A ⨯ B) ≫ (prod.fst : A ⨯ B ⟶ A) := prod.map_fst _ _
        have hf' := congrArg AddConstCat.toBase hf
        simpa only [AddConstCat.comp_toBase] using hf'.symm
      · simp only [Category.assoc, prod.map_snd, addConstProdIso_hom_snd]
        rw [prod.map_snd_assoc, prod.lift_snd_assoc, Category.assoc]
        dsimp only [eAB]
        rw [AddConstCat.isoToBaseProdIso_hom, prod.lift_snd_assoc, addConstProdIso_hom_fst]
        have hf : (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A) : Z ⟶ A ⨯ A) ≫
            prod.snd = (prod.snd : Z ⟶ A ⨯ B) ≫ (prod.fst : A ⨯ B ⟶ A) := prod.map_snd _ _
        have hf' := congrArg AddConstCat.toBase hf
        simpa only [AddConstCat.comp_toBase] using hf'.symm
    have hl3 : prod.lift (p₁ ≫ eAB.hom) (p₂ ≫ eAB.hom) ≫
        prod.map prod.snd prod.snd ≫ prod.map prod.snd prod.snd =
        prod.lift prod.fst (AddConstCat.toBase (prod.map prod.snd prod.snd : Z ⟶ B ⨯ B)) ≫
          AddConstCat.toBase (addConstProdIso P X B B).hom := by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.map_fst, addConstProdIso_hom_fst]
        rw [prod.map_fst_assoc, prod.lift_fst_assoc, Category.assoc]
        dsimp only [eAB]
        rw [AddConstCat.isoToBaseProdIso_hom, prod.lift_snd_assoc, addConstProdIso_hom_snd]
        have hf : (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B) : Z ⟶ B ⨯ B) ≫
            prod.fst = (prod.fst : Z ⟶ A ⨯ B) ≫ (prod.snd : A ⨯ B ⟶ B) := prod.map_fst _ _
        have hf' := congrArg AddConstCat.toBase hf
        simpa only [AddConstCat.comp_toBase] using hf'.symm
      · simp only [Category.assoc, prod.map_snd, addConstProdIso_hom_snd]
        rw [prod.map_snd_assoc, prod.lift_snd_assoc, Category.assoc]
        dsimp only [eAB]
        rw [AddConstCat.isoToBaseProdIso_hom, prod.lift_snd_assoc, addConstProdIso_hom_snd]
        have hf : (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B) : Z ⟶ B ⨯ B) ≫
            prod.snd = (prod.snd : Z ⟶ A ⨯ B) ≫ (prod.snd : A ⨯ B ⟶ B) := prod.map_snd _ _
        have hf' := congrArg AddConstCat.toBase hf
        simpa only [AddConstCat.comp_toBase] using hf'.symm
    rw [hl1, P.reindex_comp, Doctrine.IsElementary.reindex_diag_eq, P.reindex_top, P.top_inf,
      Category.assoc, hl2, ← P.reindex_comp, Category.assoc, hl3] at hre
    exact hre

/-- Elementary equality structure on the constant-adjunction doctrine `addConst P X`. -/
instance addConst_isElementary [P.IsElementary] : (addConst P X).IsElementary where
  exists_eq :=
    ⟨fun A ↦ P.reindex (AddConstCat.toBase (addConstProdIso P X A A).hom)
        (Doctrine.IsElementary.eq P A.obj),
      addConst_eq_candidate_axioms P X⟩

theorem addConst_eq [P.IsElementary] (A : AddConstCat P X) :
    Doctrine.IsElementary.eq (addConst P X) A =
      P.reindex (AddConstCat.toBase (addConstProdIso P X A A).hom)
        (Doctrine.IsElementary.eq P A.obj) := by
  have h := addConst_eq_candidate_axioms P X
  exact (Doctrine.IsElementary.eq_unique (addConst P X)
    (fun B ↦ P.reindex (AddConstCat.toBase (addConstProdIso P X B B).hom)
      (Doctrine.IsElementary.eq P B.obj))
    h.1 h.2.1 h.2.2 A).symm

theorem addConst_eq_reindex_inv [P.IsElementary] (A : P.C) :
    (addConst P X).reindex (addConstProdIso P X ⟨A⟩ ⟨A⟩).inv
        (Doctrine.IsElementary.eq (addConst P X) ⟨A⟩) =
      P.reindex prod.snd (Doctrine.IsElementary.eq P A) := by
  rw [addConst_eq, addConst_reindex, ← P.reindex_comp]
  have h := congrArg AddConstCat.toBase (addConstProdIso P X ⟨A⟩ ⟨A⟩).inv_hom_id
  rw [AddConstCat.comp_toBase, AddConstCat.id_toBase] at h
  rw [h]

theorem addConstHom_isElementary [P.IsElementary] : (addConstHom P X).IsElementary where
  toIsPrimary := addConstHom_isPrimary P X
  map_eq A := by
    rw [addConstHom_app, prodComparison_addConstHom, addConst_eq_reindex_inv]

theorem addConstDesc_isElementary [P.IsElementary] [R.IsElementary] (hφ : φ.IsElementary) :
    (addConstDesc P X φ c).IsElementary where
  toIsPrimary := addConstDesc_isPrimary P X φ c hφ.toIsPrimary
  map_eq A := by
    rw [addConst_eq, addConstDesc_app, φ.app_reindex, hφ.map_eq A.obj,
      ← R.reindex_comp, ← R.reindex_comp, prodComparison_addConstDesc, addConstDesc_base_map,
      Category.assoc]

/-! #### Existential and universal structures -/

private lemma addConst_reindex_fst_eq (A B : AddConstCat P X) (β : P.fiber (X ⨯ A.obj)) :
    (addConst P X).reindex (prod.fst : A ⨯ B ⟶ A) β =
      P.reindex (addConstProdBaseIso P X A B).hom (P.reindex prod.fst β) := by
  rw [addConst_reindex, ← P.reindex_comp, addConstProdBaseIso_hom_fst]

/-- Existential quantifier structure on `addConst P X`. -/
instance addConst_isExistential [P.IsExistential] : (addConst P X).IsExistential where
  exists_quant := by
    refine ⟨fun A B ↦
        (P.existsQuant (X ⨯ A.obj) B.obj).comp (P.reindex (addConstProdBaseIso P X A B).inv),
      ?_, ?_, ?_⟩
    · intro A B α β
      change P.existsQuant (X ⨯ A.obj) B.obj
          (P.reindex (addConstProdBaseIso P X A B).inv α) ≤ β ↔ _
      rw [P.existsQuant_le_iff, addConst_reindex_fst_eq]
      exact ⟨fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).hom h,
        fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).inv h⟩
    · intro A A' B f α
      change P.existsQuant (X ⨯ A.obj) B.obj
          (P.reindex (addConstProdBaseIso P X A B).inv
            (P.reindex (prod.lift prod.fst (AddConstCat.toBase (prod.map f (𝟙 B)))) α)) =
        P.reindex (prod.lift prod.fst (AddConstCat.toBase f))
          (P.existsQuant (X ⨯ A'.obj) B.obj
            (P.reindex (addConstProdBaseIso P X A' B).inv α))
      rw [← P.existsQuant_reindex_map_id, ← P.reindex_comp, ← P.reindex_comp]
      have hm : (addConstProdBaseIso P X A B).inv ≫
          prod.lift prod.fst (AddConstCat.toBase (prod.map f (𝟙 B))) =
          prod.map (prod.lift prod.fst (AddConstCat.toBase f)) (𝟙 B.obj) ≫
            (addConstProdBaseIso P X A' B).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact addConstProdBaseIso_map_id P X B f
      rw [hm]
    · intro A B α β
      change P.existsQuant (X ⨯ A.obj) B.obj
          (P.reindex (addConstProdBaseIso P X A B).inv
            ((addConst P X).inf (A ⨯ B) α ((addConst P X).reindex prod.fst β))) =
        (addConst P X).inf A
          (P.existsQuant (X ⨯ A.obj) B.obj (P.reindex (addConstProdBaseIso P X A B).inv α)) β
      rw [addConst_inf, addConst_inf, addConst_reindex_fst_eq, P.reindex_inf,
        P.reindex_hom_inv, P.existsQuant_inf_reindex_fst]

theorem addConst_existsQuant [P.IsExistential] (A B : AddConstCat P X)
    (α : P.fiber (X ⨯ (A ⨯ B).obj)) :
    (addConst P X).existsQuant A B α =
      P.existsQuant (X ⨯ A.obj) B.obj (P.reindex (addConstProdBaseIso P X A B).inv α) := by
  symm
  apply (addConst P X).eq_existsQuant_of_adj
  intro β
  rw [P.existsQuant_le_iff, addConst_reindex_fst_eq]
  exact ⟨fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).hom h,
    fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).inv h⟩

theorem addConst_existsQuant_reindex [P.IsExistential] (A B : AddConstCat P X)
    (α : P.fiber ((X ⨯ A.obj) ⨯ B.obj)) :
    (addConst P X).existsQuant A B (P.reindex (addConstProdBaseIso P X A B).hom α) =
      P.existsQuant (X ⨯ A.obj) B.obj α := by
  rw [addConst_existsQuant, P.reindex_hom_inv]

/-- Universal quantifier structure on `addConst P X`. -/
instance addConst_isUniversal [P.IsUniversal] : (addConst P X).IsUniversal where
  exists_quant := by
    refine ⟨fun A B ↦
        (P.forallQuant (X ⨯ A.obj) B.obj).comp (P.reindex (addConstProdBaseIso P X A B).inv),
      ?_, ?_⟩
    · intro A B β α
      change β ≤ P.forallQuant (X ⨯ A.obj) B.obj
          (P.reindex (addConstProdBaseIso P X A B).inv α) ↔ _
      rw [P.le_forallQuant_iff, addConst_reindex_fst_eq]
      exact ⟨fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).hom h,
        fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).inv h⟩
    · intro A A' B f α
      change P.reindex (prod.lift prod.fst (AddConstCat.toBase f))
          (P.forallQuant (X ⨯ A'.obj) B.obj
            (P.reindex (addConstProdBaseIso P X A' B).inv α)) =
        P.forallQuant (X ⨯ A.obj) B.obj
          (P.reindex (addConstProdBaseIso P X A B).inv
            (P.reindex (prod.lift prod.fst (AddConstCat.toBase (prod.map f (𝟙 B)))) α))
      rw [← P.forallQuant_reindex_map_id, ← P.reindex_comp, ← P.reindex_comp]
      have hm : prod.map (prod.lift prod.fst (AddConstCat.toBase f)) (𝟙 B.obj) ≫
          (addConstProdBaseIso P X A' B).inv =
          (addConstProdBaseIso P X A B).inv ≫
            prod.lift prod.fst (AddConstCat.toBase (prod.map f (𝟙 B))) := by
        symm
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact addConstProdBaseIso_map_id P X B f
      rw [hm]

theorem addConst_forallQuant [P.IsUniversal] (A B : AddConstCat P X)
    (α : P.fiber (X ⨯ (A ⨯ B).obj)) :
    (addConst P X).forallQuant A B α =
      P.forallQuant (X ⨯ A.obj) B.obj (P.reindex (addConstProdBaseIso P X A B).inv α) := by
  symm
  apply (addConst P X).eq_forallQuant_of_adj
  intro β
  rw [P.le_forallQuant_iff, addConst_reindex_fst_eq]
  exact ⟨fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).hom h,
    fun h ↦ by simpa using P.reindex_mono (addConstProdBaseIso P X A B).inv h⟩

theorem addConst_forallQuant_reindex [P.IsUniversal] (A B : AddConstCat P X)
    (α : P.fiber ((X ⨯ A.obj) ⨯ B.obj)) :
    (addConst P X).forallQuant A B (P.reindex (addConstProdBaseIso P X A B).hom α) =
      P.forallQuant (X ⨯ A.obj) B.obj α := by
  rw [addConst_forallQuant, P.reindex_hom_inv]

private lemma addConstProdBaseIso_inv_comp_hom (C B : P.C) :
    (addConstProdBaseIso P X ⟨C⟩ ⟨B⟩).inv ≫
        (prod.lift prod.fst (AddConstCat.toBase (addConstProdIso P X ⟨C⟩ ⟨B⟩).hom) ≫ prod.snd) =
      prod.map prod.snd (𝟙 B) := by
  rw [prod.lift_snd]
  dsimp [addConstProdBaseIso, AddConstCat.isoToBaseProdIso]
  rw [Category.assoc]
  have hinv := congrArg AddConstCat.toBase (addConstProdIso P X ⟨C⟩ ⟨B⟩).inv_hom_id
  rw [AddConstCat.comp_toBase, AddConstCat.id_toBase] at hinv
  rw [hinv]
  apply prod.hom_ext <;> simp [prod.associator]

theorem addConstHom_isExistential [P.IsExistential] : (addConstHom P X).IsExistential where
  toIsPrimary := addConstHom_isPrimary P X
  map_exists C B α := by
    rw [addConstHom_app, addConstHom_app, inv_prodComparison_addConstHom, addConst_existsQuant,
      addConst_reindex, ← P.reindex_comp, ← P.reindex_comp, Category.assoc,
      addConstProdBaseIso_inv_comp_hom, P.existsQuant_reindex_map_id]

theorem addConstHom_isUniversal [P.IsUniversal] : (addConstHom P X).IsUniversal where
  map_forall C B α := by
    rw [addConstHom_app, addConstHom_app, inv_prodComparison_addConstHom, addConst_forallQuant,
      addConst_reindex, ← P.reindex_comp, ← P.reindex_comp, Category.assoc,
      addConstProdBaseIso_inv_comp_hom, P.forallQuant_reindex_map_id]

private lemma addConstDesc_quant_morphism_eq (A B : AddConstCat P X) :
    prod.map (addConstSubst X φ c A.obj) (𝟙 (φ.base.obj B.obj)) ≫
        inv (prodComparison φ.base (X ⨯ A.obj) B.obj) ≫
        φ.base.map (addConstProdBaseIso P X A B).inv =
      inv (prodComparison (addConstDesc P X φ c).base A B) ≫
        addConstSubst X φ c (A ⨯ B).obj := by
  let isoChain :
      φ.base.obj (X ⨯ (A ⨯ B).obj) ⟶ (φ.base.obj X ⨯ φ.base.obj A.obj) ⨯ φ.base.obj B.obj :=
    φ.base.map (addConstProdBaseIso P X A B).hom ≫
      prodComparison φ.base (X ⨯ A.obj) B.obj ≫
      prod.map (prodComparison φ.base X A.obj) (𝟙 (φ.base.obj B.obj))
  have : IsIso isoChain := inferInstance
  have hlhs : (prod.map (addConstSubst X φ c A.obj) (𝟙 (φ.base.obj B.obj)) ≫
      inv (prodComparison φ.base (X ⨯ A.obj) B.obj) ≫
      φ.base.map (addConstProdBaseIso P X A B).inv) ≫ isoChain =
      prod.map (addConstSubst X φ c A.obj ≫ prodComparison φ.base X A.obj)
        (𝟙 (φ.base.obj B.obj)) := by
    dsimp only [isoChain]
    rw [Category.assoc, Category.assoc, ← Category.assoc (φ.base.map _), ← φ.base.map_comp,
      Iso.inv_hom_id, φ.base.map_id, Category.id_comp, ← Category.assoc (inv _),
      IsIso.inv_hom_id, Category.id_comp, prod.map_map, Category.id_comp]
  have hiso₁ : isoChain ≫ prod.fst ≫ prod.fst = φ.base.map prod.fst := by
    dsimp only [isoChain]
    rw [Category.assoc, Category.assoc, prod.map_fst_assoc, prodComparison_fst_assoc,
      prodComparison_fst, ← φ.base.map_comp, ← φ.base.map_comp,
      addConstProdBaseIso_hom_fst_fst]
  have hiso₂ : isoChain ≫ prod.fst ≫ prod.snd =
      φ.base.map (AddConstCat.toBase (prod.fst : A ⨯ B ⟶ A)) := by
    dsimp only [isoChain]
    rw [Category.assoc, Category.assoc, prod.map_fst_assoc, prodComparison_fst_assoc,
      prodComparison_snd, ← φ.base.map_comp, ← φ.base.map_comp,
      addConstProdBaseIso_hom_fst_snd]
  have hiso₃ : isoChain ≫ prod.snd =
      φ.base.map (AddConstCat.toBase (prod.snd : A ⨯ B ⟶ B)) := by
    dsimp only [isoChain]
    rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, prodComparison_snd,
      ← φ.base.map_comp, addConstProdBaseIso_hom_snd]
  rw [← cancel_mono isoChain, hlhs]
  apply prod.hom_ext
  · apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst_assoc, Category.assoc, prodComparison_fst,
        addConstSubst_comp_map_fst, Category.assoc, Category.assoc, hiso₁, Category.assoc,
        addConstSubst_comp_map_fst, ← Category.assoc, ← Category.assoc]
      congr 1
      exact terminal.hom_ext _ _
    · rw [Category.assoc, prod.map_fst_assoc, Category.assoc, prodComparison_snd,
        addConstSubst_comp_map_snd, Category.comp_id, Category.assoc, Category.assoc, hiso₂,
        Category.assoc]
      exact (inv_prodComparison_map_fst (addConstDesc P X φ c).base).symm
  · rw [prod.map_snd, Category.comp_id, Category.assoc, Category.assoc, hiso₃]
    exact (inv_prodComparison_map_snd (addConstDesc P X φ c).base).symm

theorem addConstDesc_isExistential [P.IsExistential] [R.IsExistential] (hφ : φ.IsExistential) :
    (addConstDesc P X φ c).IsExistential where
  toIsPrimary := addConstDesc_isPrimary P X φ c hφ.toIsPrimary
  map_exists A B α := by
    rw [addConst_existsQuant, addConstDesc_app, addConstDesc_app, hφ.map_exists,
      ← R.existsQuant_reindex_map_id, φ.app_reindex, ← R.reindex_comp, ← R.reindex_comp,
      ← R.reindex_comp, Category.assoc, addConstDesc_quant_morphism_eq]

theorem addConstDesc_isUniversal [P.IsUniversal] [R.IsUniversal] (hφ : φ.IsUniversal) :
    (addConstDesc P X φ c).IsUniversal where
  map_forall A B α := by
    rw [addConst_forallQuant, addConstDesc_app, addConstDesc_app, hφ.map_forall,
      ← R.forallQuant_reindex_map_id, φ.app_reindex, ← R.reindex_comp, ← R.reindex_comp,
      ← R.reindex_comp, Category.assoc, addConstDesc_quant_morphism_eq]

end AdditionalStructure

end Papers.arxiv_2310_08374
