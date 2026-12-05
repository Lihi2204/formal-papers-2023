module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Categories with dependent
   arrows", arXiv:2303.14754 (v1), https://arxiv.org/abs/2303.14754. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2303_14754/README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.Logic.Small.Defs

/-!
# Categories with Family-Arrows, Weak Family-Arrows, and Cofamily-Arrows

Core categorical structures for categories with family-arrows (`fam`-categories), `fam`-functors,
`fam`-natural transformations, product/slice/coslice `fam`-categories, the presheaf and category
of family-arrows, weak `fam`-categories (`wfam`-categories), and the dual cofamily-arrows
(`cofam`-categories).

## Main declarations

- `Papers.arxiv_2303_14754.FamCategory`: `fam`-category structure on a category `C`, with `Total`,
  `IsLocallySmall`, `IsSmall`, and `IsLarge`.
- `Papers.arxiv_2303_14754.FamCategory.presheaf`,
  `Papers.arxiv_2303_14754.FamCategory.CatOfElements`,
  `Papers.arxiv_2303_14754.FamCategory.CatOfElements.equivOpElements`: the `fHom`-presheaf
  `Cᵒᵖ ⥤ Type w` and the category of family-arrows `fHom(C)`.
- `Papers.arxiv_2303_14754.FamFunctor`, `Papers.arxiv_2303_14754.FamNatTrans`:
  structure-preserving functors and natural transformations between `fam`-categories, including
  identity, composition, horizontal composition, and constant `fam`-functors.
- `Papers.arxiv_2303_14754.FamCategory.prod`, `Papers.arxiv_2303_14754.FamCategory.over`,
  `Papers.arxiv_2303_14754.FamCategory.under`: product, slice, and coslice `fam`-categories with
  projection and forgetful `fam`-functors.
- `Papers.arxiv_2303_14754.WeakFamCategory`: weak `fam`-category structure with pullback functors
  along morphisms coherent up to natural isomorphism.
- `Papers.arxiv_2303_14754.CofamCategory`, `Papers.arxiv_2303_14754.CofamCategory.toFunctor`,
  `Papers.arxiv_2303_14754.CofamCategory.cofamEquivFamOp`: dual `cofam`-category structure and
  its exact equivalence with `FamCategory Cᵒᵖ`.

## Source correspondence

- `\label{def: fcat}` (Section 2, first occurrence): `Papers.arxiv_2303_14754.FamCategory`,
  `Papers.arxiv_2303_14754.FamCategory.Total`,
  `Papers.arxiv_2303_14754.FamCategory.IsLocallySmall`,
  `Papers.arxiv_2303_14754.FamCategory.IsSmall`, `Papers.arxiv_2303_14754.FamCategory.IsLarge`.
- Prose (`\label{sec: fcats}`, weak `fam`-categories):
  `Papers.arxiv_2303_14754.WeakFamCategory`.
- Prose (`\label{sec: fcats}`, `fam`-functors, `fam`-natural transformations, products, slices,
  coslices): `Papers.arxiv_2303_14754.FamFunctor`, `Papers.arxiv_2303_14754.FamNatTrans`,
  `Papers.arxiv_2303_14754.FamCategory.prod`, `Papers.arxiv_2303_14754.FamCategory.over`,
  `Papers.arxiv_2303_14754.FamCategory.under`.
- `\label{def: fcat}` (Section 2, second occurrence):
  `Papers.arxiv_2303_14754.FamCategory.presheaf`,
  `Papers.arxiv_2303_14754.FamCategory.CatOfElements`,
  `Papers.arxiv_2303_14754.FamCategory.CatOfElements.equivOpElements`.
- `\label{sec: concl}` (`cofam`-categories): `Papers.arxiv_2303_14754.CofamCategory`,
  `Papers.arxiv_2303_14754.CofamCategory.toFunctor`,
  `Papers.arxiv_2303_14754.CofamCategory.CatOfElements`,
  `Papers.arxiv_2303_14754.CofamCategory.cofamEquivFamOp`.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2303_14754

open CategoryTheory Opposite

universe w w₁ w₂ w' v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Categories with Family-Arrows -/

/-- A `fam`-category structure on a category `C` assigns to each object `a : C` a collection
`fHom a` of family-arrows and a contravariant composition operation `comp : fHom a → (b ⟶ a) →
fHom b` satisfying `(fam₁) comp l (𝟙 a) = l` and `(fam₂) comp l (g ≫ f) = comp (comp l f) g`. -/
structure FamCategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) where
  /-- The type of family-arrows over an object `a : C`. -/
  fHom : C → Type w
  /-- Contravariant composition `λ ∘ f` of a family-arrow `λ : fHom a` with `f : b ⟶ a`. -/
  comp : ∀ {a b : C}, fHom a → (b ⟶ a) → fHom b
  /-- Strict identity law `(fam₁)`: `λ ∘ 𝟙 a = λ`. -/
  comp_id : ∀ {a : C} (l : fHom a), comp l (𝟙 a) = l := by cat_disch
  /-- Strict associativity law `(fam₂)`: `λ ∘ (g ≫ f) = (λ ∘ f) ∘ g`. -/
  comp_assoc : ∀ {a b c : C} (l : fHom a) (f : b ⟶ a) (g : c ⟶ b),
    comp l (g ≫ f) = comp (comp l f) g := by cat_disch

attribute [scoped simp, scoped grind =] FamCategory.comp_id FamCategory.comp_assoc

namespace FamCategory

section Basic

variable {C : Type u} [Category.{v} C]

/-- The total collection `C₂ := Σ a : C, F.fHom a` of all family-arrows of `F`. -/
abbrev Total (F : FamCategory.{w} C) : Type (max u w) := Σ a : C, F.fHom a

/-- A `fam`-structure is locally small (relative to `Type v`) when each `F.fHom a` is `v`-small. -/
def IsLocallySmall (F : FamCategory.{w} C) : Prop := ∀ a : C, Small.{v} (F.fHom a)

/-- Characterization of `FamCategory.IsLocallySmall`. -/
@[simp, grind =]
theorem isLocallySmall_iff (F : FamCategory.{w} C) :
    F.IsLocallySmall ↔ ∀ a : C, Small.{v} (F.fHom a) :=
  Iff.rfl

/-- A `fam`-structure is small (relative to `Type v`) when the total collection `F.Total` is
`v`-small. -/
def IsSmall (F : FamCategory.{w} C) : Prop := Small.{v} F.Total

/-- Characterization of `FamCategory.IsSmall`. -/
@[simp, grind =]
theorem isSmall_iff (F : FamCategory.{w} C) : F.IsSmall ↔ Small.{v} F.Total :=
  Iff.rfl

/-- A `fam`-structure is large (relative to `Type v`) when the total collection `F.Total` is not
`v`-small (a proper class). -/
def IsLarge (F : FamCategory.{w} C) : Prop := ¬ F.IsSmall

/-- Characterization of `FamCategory.IsLarge`. -/
@[simp, grind =]
theorem isLarge_iff (F : FamCategory.{w} C) : F.IsLarge ↔ ¬ F.IsSmall :=
  Iff.rfl

/-- Equality of family-arrows induces `HEq`. -/
lemma heq_of_eq (F : FamCategory.{w} C) {a : C} {l₁ l₂ : F.fHom a} (h : l₁ = l₂) : l₁ ≍ l₂ := by
  subst h; rfl

/-- The `fHom`-presheaf `Cᵒᵖ ⥤ Type w` associated to a `fam`-category structure `F`. -/
@[expose, simps! obj map]
def presheaf (F : FamCategory.{w} C) : Cᵒᵖ ⥤ Type w where
  obj a := F.fHom a.unop
  map f := TypeCat.ofHom fun l ↦ F.comp l f.unop
  map_id _ := by ext l; simp
  map_comp f g := by ext l; simp

/-! ### 2. The Category of Family-Arrows `fHom(C)` -/

/-- Objects of the category `fHom(C)` of family-arrows of `F` are pairs `(a, λ)` with `a : C` and
`λ : F.fHom a`. -/
structure CatOfElements (F : FamCategory.{w} C) : Type (max u w) where
  /-- The underlying object `a : C`. -/
  obj : C
  /-- The family-arrow `λ : F.fHom obj`. -/
  fam : F.fHom obj

namespace CatOfElements

/-- Extensionality for objects of `F.CatOfElements`. -/
lemma ext {F : FamCategory.{w} C} {x y : F.CatOfElements} (h₁ : x.obj = y.obj)
    (h₂ : F.comp y.fam (eqToHom h₁) = x.fam) : x = y := by
  cases x
  cases y
  dsimp at h₁ h₂
  subst h₁
  rw [eqToHom_refl, F.comp_id] at h₂
  subst h₂
  rfl

/-- Morphisms `(b, μ) ⟶ (a, λ)` in `F.CatOfElements` are arrows `f : b ⟶ a` in `C` satisfying
`μ = λ ∘ f`. -/
@[ext]
structure Hom {F : FamCategory.{w} C} (x y : F.CatOfElements) : Type v where
  /-- The underlying morphism `b ⟶ a` in `C`. -/
  hom : x.obj ⟶ y.obj
  /-- Compatibility condition `λ ∘ f = μ`. -/
  comp_eq : F.comp y.fam hom = x.fam := by cat_disch

attribute [scoped simp] Hom.comp_eq

/-- Category instance on `F.CatOfElements` with compatible morphisms in `C`. -/
instance instCategory (F : FamCategory.{w} C) : Category.{v} F.CatOfElements where
  Hom := Hom
  id x := { hom := 𝟙 x.obj }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comp_eq := by rw [F.comp_assoc, g.comp_eq, f.comp_eq] }

/-- Identity morphism underlying arrow in `F.CatOfElements`. -/
@[simp, grind =]
lemma id_hom {F : FamCategory.{w} C} (x : F.CatOfElements) : (𝟙 x : x ⟶ x).hom = 𝟙 x.obj := rfl

/-- Composite morphism underlying arrow in `F.CatOfElements`. -/
@[simp, grind =]
lemma comp_hom {F : FamCategory.{w} C} {x y z : F.CatOfElements} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Extensionality for morphisms in `F.CatOfElements`. -/
@[ext]
lemma hom_ext {F : FamCategory.{w} C} {x y : F.CatOfElements} {f g : x ⟶ y} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

/-- Constructor for morphisms in `F.CatOfElements`. -/
@[expose, simps]
def homMk {F : FamCategory.{w} C} {x y : F.CatOfElements} (f : x.obj ⟶ y.obj)
    (hf : F.comp y.fam f = x.fam := by cat_disch) : x ⟶ y :=
  ⟨f, hf⟩

/-- The forgetful projection functor `fHom(C) ⥤ C`. -/
@[expose, simps]
def forget (F : FamCategory.{w} C) : F.CatOfElements ⥤ C where
  obj x := x.obj
  map f := f.hom

/-- The forgetful projection functor `F.CatOfElements ⥤ C` is faithful. -/
instance instFaithfulForget (F : FamCategory.{w} C) : (forget F).Faithful where
  map_injective h := hom_ext h

/-- Functor from `F.CatOfElements` into `(F.presheaf.Elements)ᵒᵖ`. -/
@[expose, simps!]
def toOpElements (F : FamCategory.{w} C) : F.CatOfElements ⥤ (F.presheaf.Elements)ᵒᵖ where
  obj x := op (Functor.elementsMk F.presheaf (op x.obj) x.fam)
  map f := (Functor.Elements.homMk f.hom.op f.comp_eq).op

/-- Functor from `(F.presheaf.Elements)ᵒᵖ` back to `F.CatOfElements`. -/
@[expose, simps]
def fromOpElements (F : FamCategory.{w} C) : (F.presheaf.Elements)ᵒᵖ ⥤ F.CatOfElements where
  obj x := ⟨x.unop.obj.unop, x.unop.val⟩
  map f := homMk f.unop.hom.unop f.unop.map_val

/-- Equivalence identifying the category of family-arrows `fHom(C)` with the opposite of the
category of elements of `F.presheaf : Cᵒᵖ ⥤ Type w`. -/
@[expose, simps!]
def equivOpElements (F : FamCategory.{w} C) : F.CatOfElements ≌ (F.presheaf.Elements)ᵒᵖ where
  functor := toOpElements F
  inverse := fromOpElements F
  unitIso := NatIso.ofComponents
    (fun x ↦
      { hom := homMk (𝟙 x.obj) (F.comp_id x.fam)
        inv := homMk (𝟙 x.obj) (F.comp_id x.fam)
        hom_inv_id := hom_ext (Category.comp_id _)
        inv_hom_id := hom_ext (Category.comp_id _) })
    (fun f ↦ hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  counitIso := NatIso.ofComponents
    (fun x ↦ Iso.op
      { hom := Functor.Elements.homMk (𝟙 x.unop.obj) (F.comp_id x.unop.val)
        inv := Functor.Elements.homMk (𝟙 x.unop.obj) (F.comp_id x.unop.val)
        hom_inv_id := Functor.Elements.hom_ext (Category.comp_id _)
        inv_hom_id := Functor.Elements.hom_ext (Category.comp_id _) })
    (fun f ↦ Quiver.Hom.unop_inj (Functor.Elements.hom_ext
      ((Category.id_comp f.unop.hom).trans (Category.comp_id f.unop.hom).symm)))
  functor_unitIso_comp _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Category.comp_id _))

end CatOfElements

end Basic

end FamCategory

/-! ### 3. `fam`-Functors and `fam`-Natural Transformations -/

/-- A `fam`-functor `F : (C, FC) → (D, FD)` consists of a functor `toFunctor : C ⥤ D` together
with a family-arrow map `mapFam : FC.fHom a → FD.fHom (toFunctor.obj a)` satisfying
`mapFam (FC.comp l f) = FD.comp (mapFam l) (toFunctor.map f)`. -/
structure FamFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (FC : FamCategory.{w₁} C) (FD : FamCategory.{w₂} D) : Type (max u₁ v₁ u₂ v₂ w₁ w₂) where
  /-- The underlying functor between categories. -/
  toFunctor : C ⥤ D
  /-- The action on family-arrows. -/
  mapFam : ∀ {a : C}, FC.fHom a → FD.fHom (toFunctor.obj a)
  /-- Compatibility of `mapFam` with composition of family-arrows and arrows. -/
  mapFam_comp : ∀ {a b : C} (l : FC.fHom a) (f : b ⟶ a),
    mapFam (FC.comp l f) = FD.comp (mapFam l) (toFunctor.map f) := by cat_disch

scoped[Papers.arxiv_2303_14754] attribute [simp, grind =] FamFunctor.mapFam_comp

namespace FamFunctor

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {FC : FamCategory.{w₁} C} {FD : FamCategory.{w₂} D} {FE : FamCategory.{w'} E}

/-- Extensionality for `fam`-functors. -/
@[ext (iff := false)]
theorem ext {F G : FamFunctor FC FD} (hF : F.toFunctor = G.toFunctor)
    (hM : ∀ {a : C} (l : FC.fHom a),
      F.mapFam l = FD.comp (G.mapFam l) (eqToHom (congrArg (fun K ↦ K.obj a) hF))) :
    F = G := by
  cases F with | mk F₁ Fm₁ Fc₁ =>
  cases G with | mk F₂ Fm₂ Fc₂ =>
  dsimp at hF
  subst hF
  have hMm : @Fm₁ = @Fm₂ := by
    funext a l
    simpa using hM l
  subst hMm
  rfl

/-- The identity `fam`-functor on `(C, FC)`. -/
@[expose, simps]
def id (FC : FamCategory.{w₁} C) : FamFunctor FC FC where
  toFunctor := 𝟭 C
  mapFam l := l

/-- Composition of `fam`-functors. -/
@[expose, simps]
def comp (F : FamFunctor FC FD) (G : FamFunctor FD FE) : FamFunctor FC FE where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  mapFam l := G.mapFam (F.mapFam l)
  mapFam_comp l f := by
    rw [F.mapFam_comp, G.mapFam_comp]
    rfl

/-- Left identity law for `FamFunctor.comp`. -/
@[simp]
theorem id_comp (F : FamFunctor FC FD) : (id FC).comp F = F := by
  cases F; rfl

/-- Right identity law for `FamFunctor.comp`. -/
@[simp]
theorem comp_id (F : FamFunctor FC FD) : F.comp (id FD) = F := by
  cases F; rfl

/-- Associativity of `FamFunctor.comp`. -/
@[simp]
theorem comp_assoc {B : Type*} [Category* B] {FB : FamCategory B}
    (F : FamFunctor FC FD) (G : FamFunctor FD FE) (H : FamFunctor FE FB) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  cases F; cases G; cases H; rfl

/-- The constant `fam`-functor sending all objects of `C` to `d : D` and all family-arrows of `C`
to a chosen family-arrow `μ : FD.fHom d`. -/
@[expose, simps]
def const (FC : FamCategory.{w₁} C) (FD : FamCategory.{w₂} D) (d : D) (μ : FD.fHom d) :
    FamFunctor FC FD where
  toFunctor := (Functor.const C).obj d
  mapFam _ := μ
  mapFam_comp _ _ := by simp

end

end FamFunctor

/-- A `fam`-natural transformation `η : F ⟹ G` between `fam`-functors `F, G : FamFunctor FC FD`
is a natural transformation `toNatTrans : F.toFunctor ⟶ G.toFunctor` satisfying
`FD.comp (G.mapFam l) (η.app a) = F.mapFam l` for every `a : C` and `l : FC.fHom a`. -/
@[ext]
structure FamNatTrans {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {FC : FamCategory.{w₁} C} {FD : FamCategory.{w₂} D}
    (F G : FamFunctor FC FD) : Type (max u₁ v₂) where
  /-- The underlying natural transformation. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Commutativity triangle on family-arrows. -/
  fam_comm : ∀ {a : C} (l : FC.fHom a),
    FD.comp (G.mapFam l) (toNatTrans.app a) = F.mapFam l := by cat_disch

attribute [scoped simp, scoped grind =] FamNatTrans.fam_comm

namespace FamNatTrans

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {FC : FamCategory.{w₁} C} {FD : FamCategory.{w₂} D} {FE : FamCategory.{w'} E}

/-- Identity `fam`-natural transformation. -/
@[expose, simps]
def id (F : FamFunctor FC FD) : FamNatTrans F F where
  toNatTrans := 𝟙 F.toFunctor

/-- Vertical composition of `fam`-natural transformations. -/
@[expose, simps]
def vcomp {F G H : FamFunctor FC FD} (η : FamNatTrans F G) (θ : FamNatTrans G H) :
    FamNatTrans F H where
  toNatTrans := η.toNatTrans ≫ θ.toNatTrans
  fam_comm {a} l := by
    change FD.comp (H.mapFam l) (η.toNatTrans.app a ≫ θ.toNatTrans.app a) = F.mapFam l
    rw [FD.comp_assoc, θ.fam_comm, η.fam_comm]

/-- Horizontal composition of `fam`-natural transformations. -/
@[expose, simps]
def hcomp {F₁ G₁ : FamFunctor FC FD} {F₂ G₂ : FamFunctor FD FE}
    (η : FamNatTrans F₁ G₁) (θ : FamNatTrans F₂ G₂) :
    FamNatTrans (F₁.comp F₂) (G₁.comp G₂) where
  toNatTrans := NatTrans.hcomp η.toNatTrans θ.toNatTrans
  fam_comm {a} l := by
    dsimp [FamFunctor.comp]
    rw [NatTrans.hcomp_app, FE.comp_assoc, ← G₂.mapFam_comp, η.fam_comm, θ.fam_comm]

/-- Left identity law for vertical composition of `fam`-natural transformations. -/
@[simp]
theorem id_vcomp {F G : FamFunctor FC FD} (η : FamNatTrans F G) :
    (id F).vcomp η = η := by
  ext a; simp

/-- Right identity law for vertical composition of `fam`-natural transformations. -/
@[simp]
theorem vcomp_id {F G : FamFunctor FC FD} (η : FamNatTrans F G) :
    η.vcomp (id G) = η := by
  ext a; simp

/-- Associativity of vertical composition of `fam`-natural transformations. -/
@[simp]
theorem vcomp_assoc {F G H K : FamFunctor FC FD}
    (η : FamNatTrans F G) (θ : FamNatTrans G H) (ι : FamNatTrans H K) :
    (η.vcomp θ).vcomp ι = η.vcomp (θ.vcomp ι) := by
  ext a; simp

end

end FamNatTrans

/-! ### 4. Product, Slice, and Coslice `fam`-Categories -/

namespace FamCategory

section Constructions

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Product of two `fam`-categories `(C, FC)` and `(D, FD)`. -/
@[expose, simps]
def prod (FC : FamCategory.{w₁} C) (FD : FamCategory.{w₂} D) :
    FamCategory.{max w₁ w₂} (C × D) where
  fHom p := FC.fHom p.1 × FD.fHom p.2
  comp l f := (FC.comp l.1 f.1, FD.comp l.2 f.2)
  comp_id _ := by ext <;> simp
  comp_assoc _ _ _ := by ext <;> simp

/-- First projection `fam`-functor from `FC.prod FD` to `FC`. -/
@[expose, simps]
def prodFst (FC : FamCategory.{w₁} C) (FD : FamCategory.{w₂} D) :
    FamFunctor (FC.prod FD) FC where
  toFunctor := CategoryTheory.Prod.fst C D
  mapFam l := l.1

/-- Second projection `fam`-functor from `FC.prod FD` to `FD`. -/
@[expose, simps]
def prodSnd (FC : FamCategory.{w₁} C) (FD : FamCategory.{w₂} D) :
    FamFunctor (FC.prod FD) FD where
  toFunctor := CategoryTheory.Prod.snd C D
  mapFam l := l.2

/-- Slice `fam`-category on `Over d` induced by `FC : FamCategory C`. -/
@[expose, simps]
def over (FC : FamCategory.{w} C) (d : C) : FamCategory.{w} (Over d) where
  fHom x := FC.fHom x.left
  comp l φ := FC.comp l φ.left

/-- Forgetful `fam`-functor `Over d ⥤ C` from `FC.over d` to `FC`. -/
@[expose, simps]
def overForget (FC : FamCategory.{w} C) (d : C) : FamFunctor (FC.over d) FC where
  toFunctor := Over.forget d
  mapFam l := l

/-- Coslice `fam`-category on `Under d` induced by `FC : FamCategory C`. -/
@[expose, simps]
def under (FC : FamCategory.{w} C) (d : C) : FamCategory.{w} (Under d) where
  fHom x := FC.fHom x.right
  comp l φ := FC.comp l φ.right

/-- Forgetful `fam`-functor `Under d ⥤ C` from `FC.under d` to `FC`. -/
@[expose, simps]
def underForget (FC : FamCategory.{w} C) (d : C) : FamFunctor (FC.under d) FC where
  toFunctor := Under.forget d
  mapFam l := l

end Constructions

end FamCategory

/-! ### 5. Weak `fam`-Categories -/

/-- A `wfam`-category (category with weak family-arrows) structure on `C` assigns to each object
`a : C` a category `wfHom a : Cat` and to each morphism `f : b ⟶ a` a pullback functor
`wcomp f : wfHom a ⟶ wfHom b`, together with natural coherence isomorphisms for identities and
composition. -/
structure WeakFamCategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1) (w' + 1)) where
  /-- The category of weak family-arrows over `a : C`. -/
  wfHom : C → Cat.{w', w}
  /-- Pullback functor along `f : b ⟶ a`. -/
  wcomp : ∀ {a b : C}, (b ⟶ a) → (wfHom a ⟶ wfHom b)
  /-- Weak identity law `(wfam₁)`: `wcomp (𝟙 a) ≅ 𝟙 (wfHom a)`. -/
  wcompId : ∀ (a : C), wcomp (𝟙 a) ≅ 𝟙 (wfHom a)
  /-- Weak associativity law `(wfam₂)`: `wcomp (g ≫ f) ≅ wcomp f ≫ wcomp g`. -/
  wcompComp : ∀ {a b c : C} (f : b ⟶ a) (g : c ⟶ b),
    wcomp (g ≫ f) ≅ wcomp f ≫ wcomp g

namespace WeakFamCategory

variable {C : Type u} [Category.{v} C] (W : WeakFamCategory.{w, w'} C)

/-- Action of a morphism `f : b ⟶ a` on an individual weak family-arrow `l : W.wfHom a`. -/
@[expose]
def compObj {a b : C} (l : W.wfHom a) (f : b ⟶ a) : W.wfHom b :=
  (W.wcomp f).toFunctor.obj l

/-- Definitional unfolding of `WeakFamCategory.compObj`. -/
lemma compObj_def {a b : C} (l : W.wfHom a) (f : b ⟶ a) :
    W.compObj l f = (W.wcomp f).toFunctor.obj l := rfl

/-- Object-level weak identity isomorphism `(wfam₁)`: `λ ∘ 𝟙 a ≅ λ` in `W.wfHom a`. -/
@[expose]
def compObjIdIso {a : C} (l : W.wfHom a) : W.compObj l (𝟙 a) ≅ l :=
  (Cat.Hom.toNatIso (W.wcompId a)).app l

/-- Definitional unfolding of `WeakFamCategory.compObjIdIso`. -/
lemma compObjIdIso_def {a : C} (l : W.wfHom a) :
    W.compObjIdIso l = (Cat.Hom.toNatIso (W.wcompId a)).app l := rfl

/-- Object-level weak associativity isomorphism `(wfam₂)`:
`λ ∘ (g ≫ f) ≅ (λ ∘ f) ∘ g` in `W.wfHom c`. -/
@[expose]
def compObjCompIso {a b c : C} (l : W.wfHom a) (f : b ⟶ a) (g : c ⟶ b) :
    W.compObj l (g ≫ f) ≅ W.compObj (W.compObj l f) g :=
  (Cat.Hom.toNatIso (W.wcompComp f g)).app l

/-- Definitional unfolding of `WeakFamCategory.compObjCompIso`. -/
lemma compObjCompIso_def {a b c : C} (l : W.wfHom a) (f : b ⟶ a) (g : c ⟶ b) :
    W.compObjCompIso l f g = (Cat.Hom.toNatIso (W.wcompComp f g)).app l := rfl

end WeakFamCategory

/-! ### 6. Categories with Cofamily-Arrows -/

/-- A `cofam`-category structure on `C` (dual to `FamCategory`) assigns to each object `b : C` a
collection `cofHom b` of cofamily-arrows and a covariant composition operation
`comp : (b ⟶ c) → cofHom b → cofHom c` satisfying `(cofam₁) comp (𝟙 b) p = p` and
`(cofam₂) comp (f ≫ g) p = comp g (comp f p)`. -/
structure CofamCategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) where
  /-- The type of cofamily-arrows with codomain `b : C`. -/
  cofHom : C → Type w
  /-- Covariant composition `f ∘ p` of `f : b ⟶ c` with `p : cofHom b`. -/
  comp : ∀ {b c : C}, (b ⟶ c) → cofHom b → cofHom c
  /-- Strict identity law `(cofam₁)`: `𝟙 b ∘ p = p`. -/
  comp_id : ∀ {b : C} (p : cofHom b), comp (𝟙 b) p = p := by cat_disch
  /-- Strict associativity law `(cofam₂)`: `(f ≫ g) ∘ p = g ∘ (f ∘ p)`. -/
  comp_assoc : ∀ {b c d : C} (f : b ⟶ c) (g : c ⟶ d) (p : cofHom b),
    comp (f ≫ g) p = comp g (comp f p) := by cat_disch

attribute [scoped simp, scoped grind =] CofamCategory.comp_id CofamCategory.comp_assoc

namespace CofamCategory

variable {C : Type u} [Category.{v} C]

/-- The covariant functor `C ⥤ Type w` associated to a `cofam`-category structure `K`. -/
@[expose, simps! obj map]
def toFunctor (K : CofamCategory.{w} C) : C ⥤ Type w where
  obj b := K.cofHom b
  map f := TypeCat.ofHom fun p ↦ K.comp f p
  map_id _ := by ext p; simp
  map_comp f g := by ext p; simp

/-- Objects of the category of cofamily-arrows of `K`. -/
structure CatOfElements (K : CofamCategory.{w} C) : Type (max u w) where
  /-- The underlying object `b : C`. -/
  obj : C
  /-- The cofamily-arrow `p : K.cofHom obj`. -/
  cofam : K.cofHom obj

namespace CatOfElements

/-- Morphisms `(b, p) ⟶ (c, q)` in `K.CatOfElements` are arrows `f : b ⟶ c` with `f ∘ p = q`. -/
@[ext]
structure Hom {K : CofamCategory.{w} C} (x y : K.CatOfElements) : Type v where
  /-- The underlying morphism `b ⟶ c` in `C`. -/
  hom : x.obj ⟶ y.obj
  /-- Compatibility condition `f ∘ p = q`. -/
  comp_eq : K.comp hom x.cofam = y.cofam := by cat_disch

attribute [scoped simp] Hom.comp_eq

/-- Category instance on `K.CatOfElements` with compatible morphisms in `C`. -/
instance instCategory (K : CofamCategory.{w} C) : Category.{v} K.CatOfElements where
  Hom := Hom
  id x := { hom := 𝟙 x.obj }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comp_eq := by rw [K.comp_assoc, f.comp_eq, g.comp_eq] }

/-- Identity morphism underlying arrow in `K.CatOfElements`. -/
@[simp, grind =]
lemma id_hom {K : CofamCategory.{w} C} (x : K.CatOfElements) : (𝟙 x : x ⟶ x).hom = 𝟙 x.obj := rfl

/-- Composite morphism underlying arrow in `K.CatOfElements`. -/
@[simp, grind =]
lemma comp_hom {K : CofamCategory.{w} C} {x y z : K.CatOfElements} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Extensionality for morphisms in `K.CatOfElements`. -/
@[ext]
lemma hom_ext {K : CofamCategory.{w} C} {x y : K.CatOfElements} {f g : x ⟶ y} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

/-- Constructor for morphisms in `K.CatOfElements`. -/
@[expose, simps]
def homMk {K : CofamCategory.{w} C} {x y : K.CatOfElements} (f : x.obj ⟶ y.obj)
    (hf : K.comp f x.cofam = y.cofam := by cat_disch) : x ⟶ y :=
  ⟨f, hf⟩

/-- Functor from `K.CatOfElements` into `K.toFunctor.Elements`. -/
@[expose, simps]
def toElements (K : CofamCategory.{w} C) : K.CatOfElements ⥤ K.toFunctor.Elements where
  obj x := Functor.elementsMk K.toFunctor x.obj x.cofam
  map f := Functor.Elements.homMk f.hom f.comp_eq

/-- Functor from `K.toFunctor.Elements` back to `K.CatOfElements`. -/
@[expose, simps]
def fromElements (K : CofamCategory.{w} C) : K.toFunctor.Elements ⥤ K.CatOfElements where
  obj x := ⟨x.obj, x.val⟩
  map f := homMk f.hom f.map_val

/-- Equivalence identifying `K.CatOfElements` with `(K.toFunctor).Elements`. -/
@[expose, simps!]
def equivElements (K : CofamCategory.{w} C) : K.CatOfElements ≌ K.toFunctor.Elements where
  functor := toElements K
  inverse := fromElements K
  unitIso := NatIso.ofComponents
    (fun x ↦
      { hom := homMk (𝟙 x.obj) (K.comp_id x.cofam)
        inv := homMk (𝟙 x.obj) (K.comp_id x.cofam)
        hom_inv_id := hom_ext (Category.comp_id _)
        inv_hom_id := hom_ext (Category.comp_id _) })
    (fun f ↦ hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  counitIso := NatIso.ofComponents
    (fun x ↦
      { hom := Functor.Elements.homMk (𝟙 x.obj) (K.comp_id x.val)
        inv := Functor.Elements.homMk (𝟙 x.obj) (K.comp_id x.val)
        hom_inv_id := Functor.Elements.hom_ext (Category.comp_id _)
        inv_hom_id := Functor.Elements.hom_ext (Category.comp_id _) })
    (fun f ↦ Functor.Elements.hom_ext
      ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  functor_unitIso_comp _ := Functor.Elements.hom_ext (Category.comp_id _)

end CatOfElements

/-- Exact equivalence identifying `cofam`-structures on `C` with `fam`-structures on `Cᵒᵖ`. -/
@[expose, simps]
def cofamEquivFamOp (C : Type u) [Category.{v} C] :
    CofamCategory.{w} C ≃ FamCategory.{w} Cᵒᵖ where
  toFun K :=
    { fHom := fun b ↦ K.cofHom b.unop
      comp := fun p f ↦ K.comp f.unop p
      comp_id := fun p ↦ K.comp_id p
      comp_assoc := fun p f g ↦ K.comp_assoc f.unop g.unop p }
  invFun F :=
    { cofHom := fun b ↦ F.fHom (op b)
      comp := fun f p ↦ F.comp p f.op
      comp_id := fun p ↦ F.comp_id p
      comp_assoc := fun f g p ↦ F.comp_assoc p f.op g.op }
  left_inv K := by cases K; rfl
  right_inv F := by cases F; rfl

end CofamCategory

end Papers.arxiv_2303_14754
