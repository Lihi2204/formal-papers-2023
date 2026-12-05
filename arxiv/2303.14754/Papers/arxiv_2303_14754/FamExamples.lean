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

public import Papers.arxiv_2303_14754.FamCategory
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import PaperLib.Topology.TopologicalSpace.BishopSpace.Setoid
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# Examples of Categories with Family-Arrows and Weak Family-Arrows

Formalization of all Section 2 examples of `fam`-categories and `wfam`-categories from Petrakis,
"Categories with dependent arrows" (`arXiv:2303.14754v1`), together with the alternative plain
family structure on Bishop sets and the counterexample to the literal
slice identity claim in `\label{ex: fslice}`.

## Main declarations

- `Papers.arxiv_2303_14754.FamCategory.types`: `fam`-category structure on `Type u` with
  `fHom I := I → Type v` and precomposition.
- `Papers.arxiv_2303_14754.instCategoryBishopSet`,
  `Papers.arxiv_2303_14754.indiscreteBishopSet`,
  `Papers.arxiv_2303_14754.BishopSetFamily`,
  `Papers.arxiv_2303_14754.BishopSetFamily.boolFin2`,
  `Papers.arxiv_2303_14754.FamCategory.bishSet`,
  `Papers.arxiv_2303_14754.FamCategory.bishSetPlain`: scoped category structure on canonical
  `Topology.BishopSet` with `Topology.BishopFun` morphisms, transport-equipped `I`-families of
  Bishop sets, a non-discrete type-changing family witness, and the plain `fam`-structure without
  transport maps.
- `Papers.arxiv_2303_14754.FamCategory.const`: constant `fam`-category structure on any
  category `C`.
- `Papers.arxiv_2303_14754.FamCategory.coslice`: coslice `fam`-category structure
  `fHom a := Under a`.
- `Papers.arxiv_2303_14754.FamCategory.catPresheaf`: presheaf `fam`-category structure on
  `Cat.{v, u}`.
- `Papers.arxiv_2303_14754.FamCategory.ofClassifier`,
  `Papers.arxiv_2303_14754.FamCategory.ofPowerObjects`,
  `Papers.arxiv_2303_14754.FamCategory.ofTopos`,
  `Papers.arxiv_2303_14754.FamCategory.toposTypes`: Pitts's `fam`-category structure from a
  subobject classifier, power objects, and an elementary topos, instantiated on `Type u`.
- `Papers.arxiv_2303_14754.sliceWeakFam`,
  `Papers.arxiv_2303_14754.sliceWeakFamIdIso`,
  `Papers.arxiv_2303_14754.sliceWeakFamCompIso`,
  `Papers.arxiv_2303_14754.pullbackMkIdIso`,
  `Papers.arxiv_2303_14754.not_iso_pullback_id_empty`,
  `Papers.arxiv_2303_14754.exists_not_iso_pullback_id_terminal`: weak `fam`-category structure
  on slice categories `Over a`, repaired weak identity/associativity isomorphisms, and
  counterexample to the literal claim in `\label{ex: fslice}`.

## Source correspondence

- `\label{ex: fsets}` (`arXiv:2303.14754v1`, Section 2):
  `Papers.arxiv_2303_14754.FamCategory.types`, `Papers.arxiv_2303_14754.BishopSetFamily`,
  `Papers.arxiv_2303_14754.BishopSetFamily.boolFin2`,
  `Papers.arxiv_2303_14754.FamCategory.bishSet`.
- `\label{ex: altdsets}` (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.FamCategory.bishSetPlain`.
- `\label{ex: fconst}` (`arXiv:2303.14754v1`, Section 2):
  `Papers.arxiv_2303_14754.FamCategory.const`.
- `\label{ex: fcoslice}` (`arXiv:2303.14754v1`, Section 2):
  `Papers.arxiv_2303_14754.FamCategory.coslice`.
- `\label{ex: fcat}` (`arXiv:2303.14754v1`, Section 2):
  `Papers.arxiv_2303_14754.FamCategory.catPresheaf`.
- `\label{ex: ftopos}` (`arXiv:2303.14754v1`, Section 2):
  `Papers.arxiv_2303_14754.FamCategory.ofClassifier`,
  `Papers.arxiv_2303_14754.FamCategory.ofPowerObjects`,
  `Papers.arxiv_2303_14754.FamCategory.ofTopos`,
  `Papers.arxiv_2303_14754.FamCategory.toposTypes`.
- `\label{ex: fslice}` (`arXiv:2303.14754v1`, Section 2):
  `Papers.arxiv_2303_14754.sliceWeakFam`, `Papers.arxiv_2303_14754.sliceWeakFamIdIso`,
  `Papers.arxiv_2303_14754.sliceWeakFamCompIso`, `Papers.arxiv_2303_14754.pullbackMkIdIso`,
  `Papers.arxiv_2303_14754.not_iso_pullback_id_empty`,
  `Papers.arxiv_2303_14754.exists_not_iso_pullback_id_terminal`.

## Formalization Notes

- In `arXiv:2303.14754v1`, `\label{ex: fslice}` (`main.tex` line 1472) writes that the pullback
  arrow $\lambda \circ 1_a \colon b \times_a a \to b$ is isomorphic to $1_b$ in $\mathcal{C}/b$,
  conflating the weak identity law `(wfam₁)` ($\lambda \circ 1_a \cong \lambda$ in
  $\mathcal{C}/a$, formalized in `Papers.arxiv_2303_14754.sliceWeakFamIdIso`) with the pullback
  $1_a \circ f \cong 1_b$ in $\mathcal{C}/b$ shown in the preceding diagram (formalized in
  `Papers.arxiv_2303_14754.pullbackMkIdIso`). Taking `a = PUnit` and
  `λ = Over.mk (TypeCat.ofHom Empty.elim)` in `Type 0` refutes the literal claim
  (`Papers.arxiv_2303_14754.not_iso_pullback_id_empty`,
  `Papers.arxiv_2303_14754.exists_not_iso_pullback_id_terminal`).
-/

public section

namespace Papers.arxiv_2303_14754

open CategoryTheory Opposite PaperLib PaperLib.Topology

universe w v u

/-! ### 1. Families of Sets and Types -/

namespace FamCategory

/-- The canonical `fam`-category structure on `Type u`: family-arrows over `I : Type u` are type
families `I → Type v`, composed by precomposition. -/
@[expose, simps]
def types : FamCategory.{max u (v + 1)} (Type u) where
  fHom I := I → Type v
  comp l f x := l (f x)
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

end FamCategory

/-- Scoped category instance on `Topology.BishopSet.{u}` with equality-preserving functions
`Topology.BishopFun` as morphisms. -/
scoped instance instCategoryBishopSet : Category.{u} Topology.BishopSet.{u} where
  Hom := Topology.BishopFun
  id := Topology.BishopFun.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Construct an indiscrete `Topology.BishopSet` on `α` where all elements are
setoid-equivalent. -/
@[expose]
def indiscreteBishopSet (α : Type u) : Topology.BishopSet.{u} :=
  ⟨α, ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩⟩

/-- Underlying carrier of `indiscreteBishopSet α`. -/
@[simp]
lemma indiscreteBishopSet_carrier (α : Type u) : (indiscreteBishopSet α).carrier = α := rfl

/-- Any two elements of `indiscreteBishopSet α` are setoid-equivalent. -/
@[simp]
lemma indiscreteBishopSet_rel {α : Type u} (x y : indiscreteBishopSet α) : x ≈ y := trivial

/-- A set-indexed family of Bishop sets over `I : Topology.BishopSet.{u}`: each index `i : I` has
a fiber Bishop set `fiber i : Topology.BishopSet.{v}`, and each witness `h : i ≈ j` has a
transport map `transport h : fiber i → fiber j` preserving equality and satisfying reflexivity and
transitivity coherences. -/
structure BishopSetFamily (I : Topology.BishopSet.{u}) : Type (max u (v + 1)) where
  /-- The fiber Bishop set over `i : I`. -/
  fiber : I → Topology.BishopSet.{v}
  /-- The transport map `fiber i → fiber j` witnessing `i ≈ j`. -/
  transport : ∀ {i j : I}, i ≈ j → fiber i → fiber j
  /-- Reflexivity coherence for transport maps. -/
  transport_refl : ∀ {i : I} (h : i ≈ i) (x : fiber i), transport h x ≈ x
  /-- Transitivity coherence for transport maps. -/
  transport_trans : ∀ {i j k : I} (hij : i ≈ j) (hjk : j ≈ k) (hik : i ≈ k) (x : fiber i),
    transport hjk (transport hij x) ≈ transport hik x
  /-- Transport maps respect setoid equivalence on fibers. -/
  transport_map_rel : ∀ {i j : I} (h : i ≈ j) {x y : fiber i},
    x ≈ y → transport h x ≈ transport h y

namespace BishopSetFamily

/-- Extensionality for `BishopSetFamily I`. -/
lemma ext {I : Topology.BishopSet.{u}} {l₁ l₂ : BishopSetFamily.{v, u} I}
    (hf : l₁.fiber = l₂.fiber)
    (ht : HEq (@BishopSetFamily.transport _ l₁) (@BishopSetFamily.transport _ l₂)) :
    l₁ = l₂ := by
  cases l₁
  cases l₂
  dsimp at hf ht
  subst hf
  cases ht
  rfl

/-- Symmetry coherence for `BishopSetFamily.transport`: transporting forward and back recovers
the original element up to setoid equivalence. -/
lemma transport_symm {I : Topology.BishopSet.{u}} (l : BishopSetFamily.{v, u} I)
    {i j : I} (hij : i ≈ j) (hji : j ≈ i) (x : l.fiber i) :
    l.transport hji (l.transport hij x) ≈ x :=
  Setoid.trans (l.transport_trans hij hji (Setoid.refl i) x) (l.transport_refl _ x)

/-- Each transport map bundled as a `Topology.BishopFun`. -/
@[expose]
def transportHom {I : Topology.BishopSet.{u}} (l : BishopSetFamily.{v, u} I)
    {i j : I} (h : i ≈ j) : BishopFun (l.fiber i) (l.fiber j) :=
  ⟨l.transport h, fun _ _ hxy ↦ l.transport_map_rel h hxy⟩

/-- Underlying function evaluation of `BishopSetFamily.transportHom`. -/
@[simp]
lemma transportHom_apply {I : Topology.BishopSet.{u}} (l : BishopSetFamily.{v, u} I)
    {i j : I} (h : i ≈ j) (x : l.fiber i) : l.transportHom h x = l.transport h x := rfl

/-- Constant family of Bishop sets with identity transport maps. -/
@[expose, simps]
def const (I : Topology.BishopSet.{u}) (A : Topology.BishopSet.{v}) :
    BishopSetFamily.{v, u} I where
  fiber _ := A
  transport _ x := x
  transport_refl _ _ := Setoid.refl _
  transport_trans _ _ _ _ := Setoid.refl _
  transport_map_rel {_ _} _ {_ _} hxy := hxy

/-- Non-trivial concrete `BishopSetFamily` over `indiscreteBishopSet Bool` assigning distinct
carrier types `Bool` and `Fin 2` to `false` and `true` with type-changing transport maps. -/
@[expose]
def boolFin2 : BishopSetFamily.{0, 0} (indiscreteBishopSet Bool) where
  fiber b := Bool.rec (BishopSet.ofType Bool) (BishopSet.ofType (Fin 2)) b
  transport {i j} _ :=
    match i, j with
    | false, false => id
    | true, true => id
    | false, true => fun (b : Bool) ↦ cond b (1 : Fin 2) (0 : Fin 2)
    | true, false => fun (n : Fin 2) ↦ decide (n = 1)
  transport_refl {i} _ x := by cases i <;> rfl
  transport_trans {i j k} _ _ _ x := by
    cases i <;> cases j <;> cases k
    · rfl
    · rfl
    · cases x <;> rfl
    · rfl
    · rfl
    · rcases (x : Fin 2) with ⟨_ | _ | _, hx⟩
      · rfl
      · rfl
      · exact absurd hx (by omega)
    · rfl
    · rfl
  transport_map_rel {i j} _ {x y} hxy := by
    cases i <;> cases j <;> exact congrArg _ hxy

end BishopSetFamily

namespace FamCategory

/-- The `fam`-category structure on `Topology.BishopSet.{u}`: family-arrows over `I` are
`BishopSetFamily I` equipped with transport maps, composed along `f : J ⟶ I` by reindexing fibers
and transport maps. -/
@[expose, simps! fHom comp_fiber comp_transport]
def bishSet : FamCategory.{max u (v + 1)} Topology.BishopSet.{u} where
  fHom I := BishopSetFamily.{v, u} I
  comp l f :=
    { fiber := fun j ↦ l.fiber (f.toFun j)
      transport := fun {_ _} h ↦ l.transport (f.map_rel h)
      transport_refl := fun h x ↦ l.transport_refl (f.map_rel h) x
      transport_trans := fun hij hjk hik x ↦
        l.transport_trans (f.map_rel hij) (f.map_rel hjk) (f.map_rel hik) x
      transport_map_rel := fun {_ _} h {_ _} hxy ↦
        l.transport_map_rel (f.map_rel h) hxy }
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Alternative plain `fam`-category structure on `Topology.BishopSet.{u}` without transport maps:
family-arrows over `I` are maps `I → Topology.BishopSet.{v}` precomposed along `BishopFun`
morphisms. -/
@[expose, simps!]
def bishSetPlain : FamCategory.{max u (v + 1)} Topology.BishopSet.{u} where
  fHom I := I → Topology.BishopSet.{v}
  comp l f j := l (f.toFun j)
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ### 2. Constant Families -/

/-- Constant `fam`-category structure on any category `C`: `fHom _ := C` and `comp b _ := b`. -/
@[expose, simps]
def const (C : Type u) [Category.{v} C] : FamCategory.{u} C where
  fHom _ := C
  comp b _ := b
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ### 3. Family-Arrows in the Coslice -/

/-- Coslice `fam`-category structure on any category `C`: `fHom a := Under a` and
`comp l f := Under.mk (f ≫ l.hom)`. -/
@[expose, simps]
def coslice (C : Type u) [Category.{v} C] : FamCategory.{max u v} C where
  fHom a := Under a
  comp l f := Under.mk (f ≫ l.hom)
  comp_id l := by
    cases l
    simp [Under.mk, StructuredArrow.mk]
  comp_assoc l f g := by
    simp [Category.assoc]

/-! ### 4. Families on Categories -/

/-- Presheaf `fam`-category structure on `Cat.{v, u}`: `fHom C := Cᵒᵖ ⥤ Type w` and
`comp P F := F.toFunctor.op ⋙ P`. -/
@[expose, simps]
def catPresheaf : FamCategory.{max u v (w + 1)} Cat.{v, u} where
  fHom C := Cᵒᵖ ⥤ Type w
  comp P F := F.toFunctor.op ⋙ P
  comp_id {C} P := by
    rw [Cat.Hom.id_toFunctor]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)
  comp_assoc {C D E} P F G := by
    rw [Cat.Hom.comp_toFunctor]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)

/-! ### 5. Families in a Topos -/

/-- Pitts's `fam`-category structure on a category `C` with binary products and a subobject
classifier `Ω`: `fHom a := Σ b : C, ((a ⨯ b) ⟶ Ω.Ω)` and
`comp ⟨b, e⟩ g := ⟨b, Limits.prod.map g (𝟙 b) ≫ e⟩`. -/
@[expose, simps]
noncomputable def ofClassifier (C : Type u) [Category.{v} C] [Limits.HasBinaryProducts C]
    (Ω : Subobject.Classifier C) : FamCategory.{max u v} C where
  fHom a := Σ b : C, ((a ⨯ b) ⟶ Ω.Ω)
  comp l g := ⟨l.1, Limits.prod.map g (𝟙 l.1) ≫ l.2⟩
  comp_id {a} l := by
    rcases l with ⟨b, e⟩
    have hid : Limits.prod.map (𝟙 a) (𝟙 b) = 𝟙 (a ⨯ b) := by
      apply Limits.prod.hom_ext <;> simp
    dsimp
    rw [hid, Category.id_comp]
  comp_assoc {a b c} l f g := by
    rcases l with ⟨d, e⟩
    have hmap : Limits.prod.map (g ≫ f) (𝟙 d) =
        Limits.prod.map g (𝟙 d) ≫ Limits.prod.map f (𝟙 d) := by
      apply Limits.prod.hom_ext <;> simp
    dsimp
    rw [hmap, Category.assoc]

/-- Pitts's `fam`-category structure on any category `C` with finite limits and power objects,
obtaining a subobject classifier via `HasPowerObjects.hasSubobjectClassifier`. -/
@[expose]
noncomputable def ofPowerObjects (C : Type u) [Category.{v} C] [Limits.HasFiniteLimits C]
    [HasPowerObjects C] : FamCategory.{max u v} C :=
  have hSub : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
  ofClassifier C (@HasSubobjectClassifier.exists_classifier C _ hSub).some

/-- Family-arrows of `FamCategory.ofPowerObjects C` over `a : C`. -/
@[simp]
theorem ofPowerObjects_fHom (C : Type u) [Category.{v} C] [Limits.HasFiniteLimits C]
    [HasPowerObjects C] (a : C) :
    (ofPowerObjects C).fHom a =
      Σ b : C,
        ((a ⨯ b) ⟶ @HasSubobjectClassifier.Ω C _ HasPowerObjects.hasSubobjectClassifier) :=
  rfl

/-- Composition of family-arrows in `FamCategory.ofPowerObjects C`. -/
@[simp]
theorem ofPowerObjects_comp (C : Type u) [Category.{v} C] [Limits.HasFiniteLimits C]
    [HasPowerObjects C] {a b : C} (l : (ofPowerObjects C).fHom a) (g : b ⟶ a) :
    (ofPowerObjects C).comp l g = ⟨l.1, Limits.prod.map g (𝟙 l.1) ≫ l.2⟩ := rfl

/-- Pitts's `fam`-category structure on any elementary topos `C`, obtained from its
subobject-classifier structure. -/
@[expose]
noncomputable def ofTopos (C : Type u) [Category.{v} C] [IsElementaryTopos C] :
    FamCategory.{max u v} C :=
  ofClassifier C HasSubobjectClassifier.exists_classifier.some

/-- Family-arrows of `FamCategory.ofTopos C` over `a : C`. -/
@[simp]
theorem ofTopos_fHom (C : Type u) [Category.{v} C] [IsElementaryTopos C] (a : C) :
    (ofTopos C).fHom a = Σ b : C, ((a ⨯ b) ⟶ HasSubobjectClassifier.Ω C) := rfl

/-- Composition of family-arrows in `FamCategory.ofTopos C`. -/
@[simp]
theorem ofTopos_comp (C : Type u) [Category.{v} C] [IsElementaryTopos C] {a b : C}
    (l : (ofTopos C).fHom a) (g : b ⟶ a) :
    (ofTopos C).comp l g = ⟨l.1, Limits.prod.map g (𝟙 l.1) ≫ l.2⟩ := rfl

/-- Concrete instantiation of `FamCategory.ofTopos` on the elementary topos `Type u`. -/
@[expose]
noncomputable def toposTypes : FamCategory.{u + 1} (Type u) :=
  ofTopos (Type u)

/-- Definitional unfolding of `FamCategory.toposTypes`. -/
lemma toposTypes_def : toposTypes.{u} = ofTopos (Type u) := rfl

end FamCategory

/-! ### 6. Weak Family-Arrows in the Slice and Counterexample -/

/-- Weak `fam`-category structure on any category `C` with pullbacks:
`wfHom a := Cat.of (Over a)` and `wcomp f := (Over.pullback f).toCatHom`, with weak identity and
associativity coherence isomorphisms `Over.pullbackId` and `Over.pullbackComp`. -/
@[expose, simps wfHom wcomp]
noncomputable def sliceWeakFam (C : Type u) [Category.{v} C] [Limits.HasPullbacks C] :
    WeakFamCategory.{max u v, v} C where
  wfHom a := Cat.of (Over a)
  wcomp f := (Over.pullback f).toCatHom
  wcompId a := Cat.Hom.isoMk (Over.pullbackId (X := a))
  wcompComp f g := Cat.Hom.isoMk (Over.pullbackComp g f)

/-- Object-level composition in `sliceWeakFam C` evaluates to `Over.pullback`. -/
@[simp]
lemma sliceWeakFam_compObj {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a b : C} (l : Over a) (f : b ⟶ a) :
    (sliceWeakFam C).compObj l f = (Over.pullback f).obj l := rfl

/-- Repaired weak identity isomorphism `(wfam₁)` in `Over a`:
`(Over.pullback (𝟙 a)).obj l ≅ l`. -/
@[expose]
noncomputable def sliceWeakFamIdIso {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a : C} (l : Over a) : (Over.pullback (𝟙 a)).obj l ≅ l :=
  (sliceWeakFam C).compObjIdIso l

/-- Definitional characterization of `sliceWeakFamIdIso` as `(Over.pullbackId).app l`. -/
lemma sliceWeakFamIdIso_def {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a : C} (l : Over a) : sliceWeakFamIdIso l = (Over.pullbackId (X := a)).app l := rfl

/-- Repaired weak associativity isomorphism `(wfam₂)` in `Over c`:
`(Over.pullback (g ≫ f)).obj l ≅ (Over.pullback g).obj ((Over.pullback f).obj l)`. -/
@[expose]
noncomputable def sliceWeakFamCompIso {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a b c : C} (l : Over a) (f : b ⟶ a) (g : c ⟶ b) :
    (Over.pullback (g ≫ f)).obj l ≅ (Over.pullback g).obj ((Over.pullback f).obj l) :=
  (sliceWeakFam C).compObjCompIso l f g

/-- Definitional characterization of `sliceWeakFamCompIso` as
`(Over.pullbackComp g f).app l`. -/
lemma sliceWeakFamCompIso_def {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a b c : C} (l : Over a) (f : b ⟶ a) (g : c ⟶ b) :
    sliceWeakFamCompIso l f g = (Over.pullbackComp g f).app l := rfl

/-- The slice pullback identity `1_a ∘ f ≅ 1_b` in `Over b`: pulling back `Over.mk (𝟙 a)`
along `f : b ⟶ a` yields an object isomorphic to `Over.mk (𝟙 b)`. -/
@[expose]
noncomputable def pullbackMkIdIso {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a b : C} (f : b ⟶ a) : (Over.pullback f).obj (Over.mk (𝟙 a)) ≅ Over.mk (𝟙 b) :=
  Over.isoMk (asIso (Limits.pullback.snd (𝟙 a) f)) (by simp)

/-- Definitional characterization of `pullbackMkIdIso`. -/
lemma pullbackMkIdIso_def {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {a b : C} (f : b ⟶ a) :
    pullbackMkIdIso f = Over.isoMk (asIso (Limits.pullback.snd (𝟙 a) f)) (by simp) := rfl

/-- Explicit counterexample witness in `Type 0` at `a = PUnit` and
`λ = Over.mk (TypeCat.ofHom Empty.elim)`: `(Over.pullback (𝟙 PUnit)).obj λ` is not isomorphic to
`Over.mk (𝟙 PUnit)` in `Over PUnit`. -/
theorem not_iso_pullback_id_empty :
    IsEmpty ((Over.pullback (𝟙 PUnit.{1})).obj (Over.mk (TypeCat.ofHom Empty.elim)) ≅
      Over.mk (𝟙 PUnit.{1})) :=
  ⟨fun e ↦ Empty.elim
    ((e.inv.left ≫ Limits.pullback.fst (TypeCat.ofHom Empty.elim) (𝟙 PUnit.{1})) PUnit.unit)⟩

/-- Existence of an object `a : Type 0` and slice object `l : Over a` for which
`(Over.pullback (𝟙 a)).obj l` is not isomorphic to `Over.mk (𝟙 a)` in `Over a`, witnessed by
`a = PUnit` and `l = Over.mk (TypeCat.ofHom Empty.elim)`. -/
theorem exists_not_iso_pullback_id_terminal :
    ∃ (a : Type 0) (l : Over a), IsEmpty ((Over.pullback (𝟙 a)).obj l ≅ Over.mk (𝟙 a)) :=
  ⟨PUnit, Over.mk (TypeCat.ofHom Empty.elim), not_iso_pullback_id_empty⟩

end Papers.arxiv_2303_14754
