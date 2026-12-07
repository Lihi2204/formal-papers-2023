module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Papers.arxiv_2312_00650.Basic
public import Papers.arxiv_2312_00650.OptionPreserving

import Mathlib.Tactic.FinCases

/-!
# Categories of Impartial Rulegraphs and Gamegraphs

This module formalizes the categorical theory of directed graphs, impartial rulegraphs,
gamegraphs, and game-theoretic outcomes from `arXiv:2312.00650`:

1. **Concrete categories**:
   - `Gph` (directed graphs and digraph homomorphisms `Digraph.Hom`),
   - `RGph` (`Rulegraph` with `OptionPreservingHom`),
   - `GGph` (`Gamegraph` with `OptionPreservingHom`),
   - `GGphS` (`Gamegraph` with `SourceOptionPreservingHom`), and
   - `Out` (`CategoryTheory.Discrete Outcome`, objects `P` and `N` with only identity morphisms).
2. **Subcategory functors and outcome functors**:
   - `rgphToGph : RGph ⥤ Gph` is faithful, neither full (witnessed by `fig9Map`) nor essentially
     surjective (witnessed by a self-loop digraph `loopGph`);
   - `ggphToRGph : GGph ⥤ RGph` is full and faithful, but not essentially surjective (witnessed by
     the empty rulegraph `emptyRulegraph`);
   - `ggphSToGGph : GGphS ⥤ GGph` is faithful and bijective on objects (wide), but not full
     (witnessed by `star0ToStar1`);
   - `normalOutcomeFunctor` and `misereOutcomeFunctor` from `GGphS` to `Out`.
3. **Isomorphisms**:
   - `fig10Map` exhibits a bijective morphism in `Gph` that is not an isomorphism, while
     isomorphisms in `Gph` are bijective maps preserving and reflecting arcs (`gph_isIso_iff`).
   - The inverse of a bijective option-preserving map is option preserving
     (`IsOptionPreserving.inv_isOptionPreserving`).
   - Isomorphisms in `RGph`, `GGph`, and `GGphS` coincide with bijective morphisms and with
     digraph isomorphisms, and these categories form isomorphism-closed subcategories of `Gph`.
4. **Failure of Schröder–Bernstein in `RGph`**:
   - `fig11R` and `fig11S` admit mutual injective option-preserving maps `fig11ToS` and `fig11ToR`
     yet are non-isomorphic (`fig11R_not_iso_fig11S`).
5. **Schröder–Bernstein in `GGph` and sharp correction**:
   - Mutual option-preserving gamegraph maps `α : G → H` and `β : H → G` are both source
     preserving (`bidirectional_gamegraph_isSourcePreserving`) and surjective; if either is
     injective, that map is an isomorphism and `G ≅ H` in both `GGph` and `GGphS`.

## Main declarations

- `Gph`, `OptionPreservingHom`, `RGph`, `GGph`, `SourceOptionPreservingHom`, `GGphS`, `Out`
- `rgphToGph`, `ggphToRGph`, `ggphSToGGph`, `normalOutcomeFunctor`, `misereOutcomeFunctor`
- `fig10Dom`, `fig10Cod`, `fig10Map`, `gph_isIso_iff`, `IsOptionPreserving.inv_isOptionPreserving`
- `rgph_isIso_iff_bijective`, `ggph_isIso_iff_bijective`, `ggphS_isIso_iff_bijective`
- `rgph_closed_under_iso`, `ggph_closed_under_iso`, `ggphS_closed_under_iso`
- `fig11R`, `fig11S`, `fig11ToS`, `fig11ToR`, `fig11R_not_iso_fig11S`
- `bidirectional_gamegraph_isSourcePreserving`, `ggph_schroeder_bernstein_of_injective_left`,
  `ggph_schroeder_bernstein_of_injective_right`, `ggph_schroeder_bernstein_both`
- `starOmega`, `starOmegaShift`, `line1039_counterexample`

## Source correspondence

- `main.tex` (Section `Categories` and `Gph` in `Preliminaries`):
  - Concrete categories `Gph`, `RGph`, `GGph`, `GGphS`, `Out`, subcategory inclusions, and
    outcome functors: `Gph`, `RGph`, `GGph`, `GGphS`, `Out`, `rgphToGph`, `ggphToRGph`,
    `ggphSToGGph`, `normalOutcomeFunctor`, `misereOutcomeFunctor`.
  - `\label{fig:bijective hom}`: `fig10Dom`, `fig10Cod`, `fig10Map`, `gph_isIso_iff`.
  - `\label{prop:inverse of bijective option preserving}` and `\label{prop:categoryIso}`:
    `IsOptionPreserving.inv_isOptionPreserving`, `rgph_isIso_iff_bijective`,
    `ggph_isIso_iff_bijective`, `ggphS_isIso_iff_bijective`.
  - Isomorphism-closedness of `RGph`, `GGph`, `GGphS` in `Gph`: `rgph_closed_under_iso`,
    `ggph_closed_under_iso`, `ggphS_closed_under_iso`, and `Digraph.Iso` equivalences.
  - `\label{fig:SB}`: `fig11R`, `fig11S`, `fig11ToS`, `fig11ToR`, `fig11R_not_iso_fig11S`.
  - Bidirectional source preservation and Schröder–Bernstein in `GGph`:
    `bidirectional_gamegraph_isSourcePreserving`, `ggph_schroeder_bernstein_of_injective_left`,
    `ggph_schroeder_bernstein_of_injective_right`, `ggph_schroeder_bernstein_both`.

## Formalization Notes

- `main.tex`, line 1039 states that if $\alpha : \mathsf{G} \to
  \mathsf{H}$ and $\beta : \mathsf{H} \to \mathsf{G}$ are option-preserving gamegraph maps and at
  least one of $\alpha$ or $\beta$ is injective, then *both* $\alpha$ and $\beta$ are
  isomorphisms. While the injective map is indeed an isomorphism (giving $\mathsf{G} \cong
  \mathsf{H}$), the other map need not be injective or an isomorphism; `starOmega` and
  `starOmegaShift` provide a counterexample (`line1039_counterexample`).
-/

@[expose] public section

open Function Relation CategoryTheory

namespace Papers.arxiv_2312_00650

universe u

/-! ### 1. Concrete categories `Gph`, `RGph`, `GGph`, `GGphS`, and `Out` -/

section ConcreteCategories

/-- An object of the concrete category `Gph` of directed graphs: a vertex type equipped with a
`Digraph` relation. -/
structure Gph : Type (u + 1) where
  /-- The underlying vertex type. -/
  carrier : Type u
  /-- The underlying directed graph relation. -/
  digraph : Digraph carrier

namespace Gph

instance : CoeSort Gph.{u} (Type u) := ⟨Gph.carrier⟩

attribute [coe] Gph.carrier

/-- Construct an object of `Gph` from a vertex type and a `Digraph`. -/
abbrev of {V : Type u} (D : Digraph V) : Gph.{u} := ⟨V, D⟩

/-- A morphism in `Gph`, wrapping a `Digraph.Hom`. -/
@[ext]
structure Hom (X Y : Gph.{u}) where
  _mkInternal ::
  /-- The underlying digraph homomorphism. -/
  hom' : Digraph.Hom X.digraph Y.digraph

instance : Category Gph.{u} where
  Hom X Y := Hom X Y
  id X := ⟨RelHom.id X.digraph.Adj⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory Gph.{u} (fun X Y ↦ Digraph.Hom X.digraph Y.digraph) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Unwrap a morphism in `Gph` to its underlying `Digraph.Hom`. -/
abbrev Hom.hom {X Y : Gph.{u}} (f : Hom X Y) : Digraph.Hom X.digraph Y.digraph :=
  ConcreteCategory.hom (C := Gph) f

/-- Wrap a `Digraph.Hom` as a morphism in `Gph`. -/
abbrev ofHom {X Y : Gph.{u}} (f : Digraph.Hom X.digraph Y.digraph) : X ⟶ Y :=
  ConcreteCategory.ofHom (C := Gph) f

/-- Extensionality for morphisms in `Gph` via pointwise evaluation. -/
@[ext]
lemma ext {X Y : Gph.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Left inverse evaluation for a `Gph` isomorphism. -/
lemma inv_hom_apply {X Y : Gph.{u}} (e : X ≅ Y) (x : X) : e.inv (e.hom x) = x := by simp

/-- Right inverse evaluation for a `Gph` isomorphism. -/
lemma hom_inv_apply {X Y : Gph.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by simp

end Gph

/-- A bundled option-preserving map `α : R → S` between impartial rulegraphs. -/
@[ext]
structure OptionPreservingHom (R S : Rulegraph.{u}) where
  /-- The underlying position map. -/
  toFun : R → S
  /-- Proof that `toFun` preserves option sets. -/
  map_opt : IsOptionPreserving R.digraph S.digraph toFun

namespace OptionPreservingHom

instance (R S : Rulegraph.{u}) : FunLike (OptionPreservingHom R S) R S where
  coe := toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Evaluation of a constructed `OptionPreservingHom` equals the underlying function. -/
@[simp] theorem coe_mk {R S : Rulegraph.{u}} (f : R → S)
    (hf : IsOptionPreserving R.digraph S.digraph f) :
    ((⟨f, hf⟩ : OptionPreservingHom R S) : R → S) = f := rfl

/-- The identity option-preserving map on a rulegraph. -/
def id (R : Rulegraph.{u}) : OptionPreservingHom R R where
  toFun := _root_.id
  map_opt := isOptionPreserving_id R.digraph

/-- Coercion of `OptionPreservingHom.id`. -/
@[simp] theorem coe_id (R : Rulegraph.{u}) :
    ((id R : OptionPreservingHom R R) : R → R) = _root_.id := rfl

/-- Composition of two option-preserving rulegraph maps. -/
def comp {R S T : Rulegraph.{u}} (g : OptionPreservingHom S T)
    (f : OptionPreservingHom R S) : OptionPreservingHom R T where
  toFun := g ∘ f
  map_opt := g.map_opt.comp f.map_opt

/-- Coercion of `OptionPreservingHom.comp`. -/
@[simp] theorem coe_comp {R S T : Rulegraph.{u}} (g : OptionPreservingHom S T)
    (f : OptionPreservingHom R S) :
    ((comp g f : OptionPreservingHom R T) : R → T) = g ∘ f := rfl

end OptionPreservingHom

/-- The concrete category `RGph` of impartial rulegraphs and option-preserving maps. -/
abbrev RGph : Type (u + 1) := Rulegraph.{u}

namespace RGph

/-- A morphism in `RGph`, wrapping an `OptionPreservingHom`. -/
@[ext]
structure Hom (R S : RGph.{u}) where
  _mkInternal ::
  /-- The underlying option-preserving map. -/
  hom' : OptionPreservingHom R S

instance : Category RGph.{u} where
  Hom R S := Hom R S
  id R := ⟨OptionPreservingHom.id R⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory RGph.{u} OptionPreservingHom where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Unwrap an `RGph` morphism to its underlying `OptionPreservingHom`. -/
abbrev Hom.hom {R S : RGph.{u}} (f : Hom R S) : OptionPreservingHom R S :=
  ConcreteCategory.hom (C := RGph) f

/-- Wrap an `OptionPreservingHom` as a morphism in `RGph`. -/
abbrev ofHom {R S : RGph.{u}} (f : OptionPreservingHom R S) : R ⟶ S :=
  ConcreteCategory.ofHom (C := RGph) f

/-- Extensionality for morphisms in `RGph` via pointwise evaluation. -/
@[ext]
lemma ext {R S : RGph.{u}} {f g : R ⟶ S} (w : ∀ p : R, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Every morphism in `RGph` is option preserving. -/
theorem Hom.map_opt {R S : RGph.{u}} (f : R ⟶ S) :
    IsOptionPreserving R.digraph S.digraph f :=
  f.hom.map_opt

/-- Left inverse evaluation for an `RGph` isomorphism. -/
lemma inv_hom_apply {R S : RGph.{u}} (e : R ≅ S) (p : R) : e.inv (e.hom p) = p := by simp

/-- Right inverse evaluation for an `RGph` isomorphism. -/
lemma hom_inv_apply {R S : RGph.{u}} (e : R ≅ S) (q : S) : e.hom (e.inv q) = q := by simp

end RGph

/-- Two gamegraphs with the same underlying rulegraph are equal (since `start` is the unique
source). -/
theorem Gamegraph.ext_toRulegraph {G H : Gamegraph.{u}} (h : G.toRulegraph = H.toRulegraph) :
    G = H := by
  cases G with | mk RG sG hsG huG hrG =>
  cases H with | mk RH sH hsH huH hrH =>
  dsimp only at h
  subst h
  have hs : sG = sH := huH sG hsG
  subst hs
  rfl

/-- The concrete category `GGph` of impartial gamegraphs and option-preserving maps. -/
abbrev GGph : Type (u + 1) := Gamegraph.{u}

namespace GGph

/-- A morphism in `GGph`, wrapping an `OptionPreservingHom` on the underlying rulegraphs. -/
@[ext]
structure Hom (G H : GGph.{u}) where
  _mkInternal ::
  /-- The underlying option-preserving map between underlying rulegraphs. -/
  hom' : OptionPreservingHom G.toRulegraph H.toRulegraph

instance : Category GGph.{u} where
  Hom G H := Hom G H
  id G := ⟨OptionPreservingHom.id G.toRulegraph⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance :
    ConcreteCategory GGph.{u} (fun G H ↦ OptionPreservingHom G.toRulegraph H.toRulegraph) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Unwrap a `GGph` morphism to its underlying `OptionPreservingHom`. -/
abbrev Hom.hom {G H : GGph.{u}} (f : Hom G H) :
    OptionPreservingHom G.toRulegraph H.toRulegraph :=
  ConcreteCategory.hom (C := GGph) f

/-- Wrap an `OptionPreservingHom` as a morphism in `GGph`. -/
abbrev ofHom {G H : GGph.{u}} (f : OptionPreservingHom G.toRulegraph H.toRulegraph) : G ⟶ H :=
  ConcreteCategory.ofHom (C := GGph) f

/-- Extensionality for morphisms in `GGph` via pointwise evaluation. -/
@[ext]
lemma ext {G H : GGph.{u}} {f g : G ⟶ H} (w : ∀ p : G, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Every morphism in `GGph` is option preserving. -/
theorem Hom.map_opt {G H : GGph.{u}} (f : G ⟶ H) :
    IsOptionPreserving G.digraph H.digraph f :=
  f.hom.map_opt

/-- Left inverse evaluation for a `GGph` isomorphism. -/
lemma inv_hom_apply {G H : GGph.{u}} (e : G ≅ H) (p : G) : e.inv (e.hom p) = p := by simp

/-- Right inverse evaluation for a `GGph` isomorphism. -/
lemma hom_inv_apply {G H : GGph.{u}} (e : G ≅ H) (q : H) : e.hom (e.inv q) = q := by simp

end GGph

/-- A bundled option- and source-preserving map `α : G → H` between gamegraphs. -/
@[ext]
structure SourceOptionPreservingHom (G H : Gamegraph.{u}) where
  /-- The underlying position map. -/
  toFun : G → H
  /-- Proof that `toFun` preserves option sets. -/
  map_opt : IsOptionPreserving G.digraph H.digraph toFun
  /-- Proof that `toFun` preserves the starting position. -/
  map_start : IsSourcePreserving G H toFun

namespace SourceOptionPreservingHom

instance (G H : Gamegraph.{u}) : FunLike (SourceOptionPreservingHom G H) G H where
  coe := toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Evaluation of a constructed `SourceOptionPreservingHom` equals the underlying function. -/
@[simp] theorem coe_mk {G H : Gamegraph.{u}} (f : G → H)
    (hf : IsOptionPreserving G.digraph H.digraph f) (hs : IsSourcePreserving G H f) :
    ((⟨f, hf, hs⟩ : SourceOptionPreservingHom G H) : G → H) = f := rfl

/-- Forget source preservation to obtain an `OptionPreservingHom` on underlying rulegraphs. -/
def toOptionPreservingHom {G H : Gamegraph.{u}} (f : SourceOptionPreservingHom G H) :
    OptionPreservingHom G.toRulegraph H.toRulegraph :=
  ⟨f.toFun, f.map_opt⟩

/-- Coercion of `toOptionPreservingHom`. -/
@[simp] theorem coe_toOptionPreservingHom {G H : Gamegraph.{u}}
    (f : SourceOptionPreservingHom G H) :
    ((f.toOptionPreservingHom : OptionPreservingHom G.toRulegraph H.toRulegraph) : G → H) = f :=
  rfl

/-- The identity source- and option-preserving map on a gamegraph. -/
def id (G : Gamegraph.{u}) : SourceOptionPreservingHom G G where
  toFun := _root_.id
  map_opt := isOptionPreserving_id G.digraph
  map_start := isSourcePreserving_id G

/-- Coercion of `SourceOptionPreservingHom.id`. -/
@[simp] theorem coe_id (G : Gamegraph.{u}) :
    ((id G : SourceOptionPreservingHom G G) : G → G) = _root_.id := rfl

/-- Composition of two source- and option-preserving gamegraph maps. -/
def comp {G H K : Gamegraph.{u}} (g : SourceOptionPreservingHom H K)
    (f : SourceOptionPreservingHom G H) : SourceOptionPreservingHom G K where
  toFun := g ∘ f
  map_opt := g.map_opt.comp f.map_opt
  map_start := g.map_start.comp f.map_start

/-- Coercion of `SourceOptionPreservingHom.comp`. -/
@[simp] theorem coe_comp {G H K : Gamegraph.{u}} (g : SourceOptionPreservingHom H K)
    (f : SourceOptionPreservingHom G H) :
    ((comp g f : SourceOptionPreservingHom G K) : G → K) = g ∘ f := rfl

end SourceOptionPreservingHom

/-- Object wrapper for `Gamegraph.{u}` in the concrete category `GGphS` of gamegraphs with
source- and option-preserving morphisms. -/
structure GGphS : Type (u + 1) where
  /-- Construct an object of `GGphS` from a `Gamegraph`. -/
  of ::
  /-- The underlying gamegraph. -/
  toGamegraph : Gamegraph.{u}

namespace GGphS

/-- Extensionality for objects of `GGphS`. -/
theorem obj_ext {G H : GGphS.{u}} (h : G.toGamegraph = H.toGamegraph) : G = H := by
  cases G; cases H; simp_all

instance : CoeSort GGphS.{u} (Type u) := ⟨fun G ↦ G.toGamegraph.carrier⟩

attribute [coe] GGphS.toGamegraph

/-- A morphism in `GGphS`, wrapping a `SourceOptionPreservingHom`. -/
@[ext]
structure Hom (G H : GGphS.{u}) where
  _mkInternal ::
  /-- The underlying source- and option-preserving gamegraph map. -/
  hom' : SourceOptionPreservingHom G.toGamegraph H.toGamegraph

instance : Category GGphS.{u} where
  Hom G H := Hom G H
  id G := ⟨SourceOptionPreservingHom.id G.toGamegraph⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory GGphS.{u}
    (fun G H ↦ SourceOptionPreservingHom G.toGamegraph H.toGamegraph) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Unwrap a `GGphS` morphism to its underlying `SourceOptionPreservingHom`. -/
abbrev Hom.hom {G H : GGphS.{u}} (f : Hom G H) :
    SourceOptionPreservingHom G.toGamegraph H.toGamegraph :=
  ConcreteCategory.hom (C := GGphS) f

/-- Wrap a `SourceOptionPreservingHom` as a morphism in `GGphS`. -/
abbrev ofHom {G H : GGphS.{u}} (f : SourceOptionPreservingHom G.toGamegraph H.toGamegraph) :
    G ⟶ H :=
  ConcreteCategory.ofHom (C := GGphS) f

/-- Extensionality for morphisms in `GGphS` via pointwise evaluation. -/
@[ext]
lemma ext {G H : GGphS.{u}} {f g : G ⟶ H} (w : ∀ p : G, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Every morphism in `GGphS` is option preserving. -/
theorem Hom.map_opt {G H : GGphS.{u}} (f : G ⟶ H) :
    IsOptionPreserving G.toGamegraph.digraph H.toGamegraph.digraph f :=
  f.hom.map_opt

/-- Every morphism in `GGphS` is source preserving. -/
theorem Hom.map_start {G H : GGphS.{u}} (f : G ⟶ H) :
    IsSourcePreserving G.toGamegraph H.toGamegraph f :=
  f.hom.map_start

/-- Every morphism in `GGphS` is surjective. -/
theorem surjective {G H : GGphS.{u}} (f : G ⟶ H) : Function.Surjective f :=
  (isSourcePreserving_iff_surjective f.map_opt).mp f.map_start

/-- Left inverse evaluation for a `GGphS` isomorphism. -/
lemma inv_hom_apply {G H : GGphS.{u}} (e : G ≅ H) (p : G) : e.inv (e.hom p) = p := by simp

/-- Right inverse evaluation for a `GGphS` isomorphism. -/
lemma hom_inv_apply {G H : GGphS.{u}} (e : G ≅ H) (q : H) : e.hom (e.inv q) = q := by simp

end GGphS

/-- The discrete category `Out` of game-theoretic outcomes (`P` and `N`), whose only morphisms are
identities. -/
abbrev Out : Type := CategoryTheory.Discrete Outcome

/-- Every object of `Out` is either `Discrete.mk .P` or `Discrete.mk .N`. -/
theorem out_eq_P_or_N (X : Out) :
    X = CategoryTheory.Discrete.mk .P ∨ X = CategoryTheory.Discrete.mk .N := by
  rcases X with ⟨o⟩
  cases o with
  | P => exact .inl rfl
  | N => exact .inr rfl

/-- Every endomorphism in `Out` is the identity morphism. -/
theorem out_endo_eq_id {X : Out} (f : X ⟶ X) : f = 𝟙 X :=
  CategoryTheory.Discrete.hom_eq

/-- There are no morphisms from `P` to `N` in `Out`. -/
theorem out_isEmpty_hom_P_N :
    IsEmpty (CategoryTheory.Discrete.mk Outcome.P ⟶ CategoryTheory.Discrete.mk Outcome.N) :=
  ⟨fun f ↦ by cases CategoryTheory.Discrete.eq_of_hom f⟩

/-- There are no morphisms from `N` to `P` in `Out`. -/
theorem out_isEmpty_hom_N_P :
    IsEmpty (CategoryTheory.Discrete.mk Outcome.N ⟶ CategoryTheory.Discrete.mk Outcome.P) :=
  ⟨fun f ↦ by cases CategoryTheory.Discrete.eq_of_hom f⟩

end ConcreteCategories

/-! ### 2. Subcategory functors and outcome functors -/

section SubcategoryFunctors

/-- Inclusion functor `RGph ⥤ Gph`, sending each option-preserving map to its underlying digraph
homomorphism. -/
def rgphToGph : RGph.{u} ⥤ Gph.{u} where
  obj R := ⟨R.carrier, R.digraph⟩
  map f := Gph.ofHom ⟨f, fun hpq ↦ f.hom.map_opt.map_adj hpq⟩

instance : CategoryTheory.HasForget₂ RGph.{u} Gph.{u} where
  forget₂ := rgphToGph

/-- Evaluation of `rgphToGph.map f` on a position. -/
@[simp] theorem rgphToGph_map_apply {R S : RGph.{u}} (f : R ⟶ S) (p : R) :
    rgphToGph.map f p = f p := rfl

/-- `rgphToGph` is injective on objects. -/
theorem rgphToGph_obj_injective : Function.Injective rgphToGph.{u}.obj := by
  intro R S h
  cases R; cases S; cases h; rfl

/-- `rgphToGph` is faithful. -/
instance : rgphToGph.{u}.Faithful where
  map_injective h := RGph.ext fun p ↦ ConcreteCategory.congr_hom h p

/-- Faithful digraph homomorphism in `Gph` between `fig9Dom` and `fig9Cod` induced by `fig9Map`. -/
def fig9GphHom : rgphToGph.{0}.obj fig9Dom ⟶ rgphToGph.{0}.obj fig9Cod :=
  Gph.ofHom ⟨fig9Map, fig9_faithful_not_optPreserving_and_not_valuations.1.1⟩

/-- `fig9GphHom` does not lie in the image of `rgphToGph.map`, proving `rgphToGph` is not full. -/
theorem fig9GphHom_not_in_image :
    ¬ ∃ f : fig9Dom ⟶ fig9Cod, rgphToGph.map f = fig9GphHom := by
  rintro ⟨f, hf⟩
  have hfun : (f : Fin 2 → Fin 4) = fig9Map := funext fun p ↦ ConcreteCategory.congr_hom hf p
  exact fig9_faithful_not_optPreserving_and_not_valuations.2.1 (hfun ▸ f.map_opt)

/-- `rgphToGph` is not full (witnessed at universe `0` by `fig9Map`). -/
theorem rgphToGph_not_full : ¬ rgphToGph.{0}.Full := by
  intro hfull
  exact fig9GphHom_not_in_image (hfull.map_surjective fig9GphHom)

/-- One-vertex digraph with a self-loop in universe `u`, which cannot lie in the essential image
of `rgphToGph`. -/
def loopGph : Gph.{u} where
  carrier := PUnit.{u + 1}
  digraph := ⊤

/-- `rgphToGph` is not essentially surjective in any universe (hence not wide). -/
theorem rgphToGph_not_essSurj : ¬ rgphToGph.{u}.EssSurj := by
  intro hess
  obtain ⟨R, ⟨e⟩⟩ := hess.mem_essImage loopGph.{u}
  have hadj : R.digraph.Adj (e.inv PUnit.unit) (e.inv PUnit.unit) :=
    e.inv.hom.map_rel (by trivial : (⊤ : Digraph PUnit.{u + 1}).Adj PUnit.unit PUnit.unit)
  exact R.isAcyclic (e.inv PUnit.unit) (TransGen.single hadj)

/-- `rgphToGph` is not surjective on objects. -/
theorem rgphToGph_not_surjective_obj : ¬ Function.Surjective rgphToGph.{u}.obj := by
  rintro hsurj
  obtain ⟨R, hR⟩ := hsurj loopGph.{u}
  let x : R := (eqToIso hR).inv PUnit.unit
  have hadj : R.digraph.Adj x x :=
    (eqToIso hR).inv.hom.map_rel
      (by trivial : (⊤ : Digraph PUnit.{u + 1}).Adj PUnit.unit PUnit.unit)
  exact R.isAcyclic x (TransGen.single hadj)

/-- Inclusion functor `GGph ⥤ RGph`, sending each gamegraph to its underlying rulegraph. -/
def ggphToRGph : GGph.{u} ⥤ RGph.{u} where
  obj G := G.toRulegraph
  map f := RGph.ofHom f.hom

instance : CategoryTheory.HasForget₂ GGph.{u} RGph.{u} where
  forget₂ := ggphToRGph

/-- Evaluation of `ggphToRGph.map f` on a position. -/
@[simp] theorem ggphToRGph_map_apply {G H : GGph.{u}} (f : G ⟶ H) (p : G) :
    ggphToRGph.map f p = f p := rfl

/-- `ggphToRGph` is injective on objects. -/
theorem ggphToRGph_obj_injective : Function.Injective ggphToRGph.{u}.obj :=
  fun _ _ h ↦ Gamegraph.ext_toRulegraph h

/-- `ggphToRGph` is full. -/
instance : ggphToRGph.{u}.Full where
  map_surjective f := ⟨GGph.ofHom f.hom, rfl⟩

/-- `ggphToRGph` is faithful. -/
instance : ggphToRGph.{u}.Faithful where
  map_injective h := GGph.ext fun p ↦ ConcreteCategory.congr_hom h p

/-- The empty rulegraph in universe `u`, having no starting position. -/
def emptyRulegraph : RGph.{u} where
  carrier := PEmpty.{u + 1}
  digraph := ⊥
  wellFounded_flip := ⟨fun x ↦ x.elim⟩

/-- `ggphToRGph` is not essentially surjective in any universe (hence not wide). -/
theorem ggphToRGph_not_essSurj : ¬ ggphToRGph.{u}.EssSurj := by
  intro hess
  obtain ⟨G, ⟨e⟩⟩ := hess.mem_essImage emptyRulegraph.{u}
  exact (e.hom G.start).elim

/-- `ggphToRGph` is not surjective on objects. -/
theorem ggphToRGph_not_surjective_obj : ¬ Function.Surjective ggphToRGph.{u}.obj := by
  intro hsurj
  obtain ⟨G, hG⟩ := hsurj emptyRulegraph.{u}
  exact (cast (congrArg Rulegraph.carrier hG) G.start).elim

/-- Inclusion functor `GGphS ⥤ GGph`, forgetting source preservation. -/
def ggphSToGGph : GGphS.{u} ⥤ GGph.{u} where
  obj G := G.toGamegraph
  map f := GGph.ofHom f.hom.toOptionPreservingHom

instance : CategoryTheory.HasForget₂ GGphS.{u} GGph.{u} where
  forget₂ := ggphSToGGph

/-- Evaluation of `ggphSToGGph.map f` on a position. -/
@[simp] theorem ggphSToGGph_map_apply {G H : GGphS.{u}} (f : G ⟶ H) (p : G) :
    ggphSToGGph.map f p = f p := rfl

/-- `ggphSToGGph` is faithful. -/
instance : ggphSToGGph.{u}.Faithful where
  map_injective h := GGphS.ext fun p ↦ ConcreteCategory.congr_hom h p

/-- `ggphSToGGph` is surjective on objects (hence wide). -/
theorem ggphSToGGph_obj_surjective : Function.Surjective ggphSToGGph.{u}.obj :=
  fun G ↦ ⟨GGphS.of G, rfl⟩

/-- `ggphSToGGph` is bijective on objects. -/
theorem ggphSToGGph_obj_bijective : Function.Bijective ggphSToGGph.{u}.obj :=
  ⟨fun _ _ h ↦ GGphS.obj_ext h, ggphSToGGph_obj_surjective⟩

/-- `ggphSToGGph` is essentially surjective. -/
instance : ggphSToGGph.{u}.EssSurj where
  mem_essImage G := ⟨GGphS.of G, ⟨Iso.refl _⟩⟩

/-- One-vertex terminal gamegraph `⋆0` in universe `u`. -/
def star0Gamegraph : Gamegraph.{u} where
  carrier := PUnit.{u + 1}
  digraph := ⊥
  wellFounded_flip := ⟨fun u ↦ ⟨u, fun _ h ↦ h.elim⟩⟩
  start := PUnit.unit
  isSource_start _ h := h.elim
  unique_source _ _ := rfl
  reachable _ := .refl

/-- Two-vertex gamegraph `⋆1` (`1 → 0`) in universe `u`. -/
def star1Gamegraph : Gamegraph.{u} where
  carrier := ULift.{u} (Fin 2)
  digraph := ⟨fun u v ↦ u.down = 1 ∧ v.down = 0⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun x ↦ x.down.1)
    fun {u v} ⟨hu, hv⟩ ↦ by rw [hu, hv]; decide
  start := ⟨1⟩
  isSource_start _ h := by cases h.2
  unique_source s hs := by
    rcases s with ⟨s⟩
    fin_cases s
    · exact (hs ⟨1⟩ ⟨rfl, rfl⟩).elim
    · rfl
  reachable p := by
    rcases p with ⟨p⟩
    fin_cases p
    · exact .single ⟨rfl, rfl⟩
    · exact .refl

/-- Option-preserving map from `star0Gamegraph` to `star1Gamegraph` sending `PUnit.unit ↦ ⟨0⟩`. -/
def star0ToStar1 : star0Gamegraph.{u} ⟶ star1Gamegraph.{u} :=
  GGph.ofHom
    { toFun := fun _ ↦ ⟨0⟩
      map_opt := fun _ ↦ by
        ext ⟨w⟩
        change (0 : Fin 2) = 1 ∧ w = 0 ↔
          ∃ q : PUnit.{u + 1}, False ∧ (⟨0⟩ : ULift.{u} (Fin 2)) = ⟨w⟩
        simp }

/-- `star0ToStar1` does not preserve the starting position (`⟨0⟩ ≠ ⟨1⟩`). -/
theorem star0ToStar1_not_sourcePreserving :
    ¬ IsSourcePreserving star0Gamegraph.{u} star1Gamegraph.{u} star0ToStar1 := by
  intro h
  have h01 : (0 : Fin 2) = 1 := congrArg ULift.down h
  exact absurd h01 (by decide)

/-- `ggphSToGGph` is not full (witnessed by `star0ToStar1`). -/
theorem ggphSToGGph_not_full : ¬ ggphSToGGph.{u}.Full := by
  intro hfull
  obtain ⟨f, hmap⟩ := hfull.map_surjective star0ToStar1
  have hsrc : IsSourcePreserving star0Gamegraph.{u} star1Gamegraph.{u} star0ToStar1 := by
    have hf : (f : PUnit.{u + 1} → ULift.{u} (Fin 2)) = star0ToStar1 :=
      funext fun x ↦ ConcreteCategory.congr_hom hmap x
    exact hf ▸ f.map_start
  exact star0ToStar1_not_sourcePreserving hsrc

/-- Functor `GGphS ⥤ Out` sending each gamegraph to its normal-play outcome. -/
noncomputable def normalOutcomeFunctor : GGphS.{u} ⥤ Out where
  obj G := CategoryTheory.Discrete.mk G.toGamegraph.normalOutcome
  map f := CategoryTheory.Discrete.eqToHom'
    (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving
      f.hom.map_opt f.hom.map_start).2.1
  map_id _ := CategoryTheory.Discrete.hom_eq
  map_comp _ _ := CategoryTheory.Discrete.hom_eq

/-- Functor `GGphS ⥤ Out` sending each gamegraph to its misère-play outcome. -/
noncomputable def misereOutcomeFunctor : GGphS.{u} ⥤ Out where
  obj G := CategoryTheory.Discrete.mk G.toGamegraph.misereOutcome
  map f := CategoryTheory.Discrete.eqToHom'
    (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving
      f.hom.map_opt f.hom.map_start).2.2.1
  map_id _ := CategoryTheory.Discrete.hom_eq
  map_comp _ _ := CategoryTheory.Discrete.hom_eq

/-- Object action of `normalOutcomeFunctor`. -/
@[simp] theorem normalOutcomeFunctor_obj (G : GGphS.{u}) :
    (normalOutcomeFunctor.obj G).as = G.toGamegraph.normalOutcome := rfl

/-- Object action of `misereOutcomeFunctor`. -/
@[simp] theorem misereOutcomeFunctor_obj (G : GGphS.{u}) :
    (misereOutcomeFunctor.obj G).as = G.toGamegraph.misereOutcome := rfl

/-- `star0Gamegraph` has normal outcome `P` and misère outcome `N`, whereas `star1Gamegraph` has
normal outcome `N` and misère outcome `P`, so `GGph` morphisms need not preserve outcomes. -/
theorem star0_star1_outcomes :
    star0Gamegraph.{u}.normalOutcome = .P ∧
    star0Gamegraph.{u}.misereOutcome = .N ∧
    star1Gamegraph.{u}.normalOutcome = .N ∧
    star1Gamegraph.{u}.misereOutcome = .P := by
  have hs0 : star0Gamegraph.{u}.digraph.IsSink star0Gamegraph.{u}.start := fun _ h ↦ h.elim
  have h10 : star1Gamegraph.{u}.digraph.Adj (star1Gamegraph.{u}.start) ⟨0⟩ := ⟨rfl, rfl⟩
  have hs10 : star1Gamegraph.{u}.digraph.IsSink (⟨0⟩ : ULift.{u} (Fin 2)) :=
    fun _ h ↦ by cases h.1
  have hnorm1 : star1Gamegraph.{u}.normalOutcome = .N :=
    (normalOutcome_eq_N_iff (hwf := star1Gamegraph.wellFounded_flip)).mpr
      ⟨⟨0⟩, h10, normalOutcome_eq_P_of_isSink hs10⟩
  have hmis1 : star1Gamegraph.{u}.misereOutcome = .P :=
    (misereOutcome_eq_P_iff_of_not_isSink (hwf := star1Gamegraph.wellFounded_flip)
      (fun h ↦ h ⟨0⟩ h10)).mpr fun ⟨q⟩ hq ↦ by
      have hq0 : q = 0 := hq.2
      subst hq0
      exact misereOutcome_eq_N_of_isSink hs10
  exact ⟨normalOutcome_eq_P_of_isSink (hwf := star0Gamegraph.wellFounded_flip) hs0,
    misereOutcome_eq_N_of_isSink (hwf := star0Gamegraph.wellFounded_flip) hs0, hnorm1, hmis1⟩

end SubcategoryFunctors

/-! ### 3. Isomorphisms in `Gph`, `RGph`, `GGph`, and `GGphS` -/

section Isomorphisms

/-- The empty digraph on `Fin 2` (`K₂ᶜ`). -/
def fig10Dom : Gph.{0} where
  carrier := Fin 2
  digraph := ⊥

/-- The single-arc digraph `0 → 1` on `Fin 2` (`K₂`). -/
def fig10Cod : Gph.{0} where
  carrier := Fin 2
  digraph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩

/-- The identity function as a `Gph` morphism `fig10Dom ⟶ fig10Cod`. -/
def fig10Map : fig10Dom ⟶ fig10Cod :=
  Gph.ofHom ⟨id, fun {_ _} h ↦ False.elim h⟩

/-- `fig10Map` is a bijective morphism in `Gph`. -/
theorem fig10Map_bijective : Function.Bijective fig10Map := Function.bijective_id

/-- `fig10Map` is not an isomorphism in `Gph`. -/
theorem fig10Map_not_isIso : ¬ IsIso fig10Map := by
  intro hiso
  let g : fig10Cod ⟶ fig10Dom := inv fig10Map
  have hinv : ∀ x : Fin 2, g x = x := fun x ↦ by
    have h := ConcreteCategory.congr_hom (IsIso.hom_inv_id fig10Map) x
    change g (fig10Map x) = x at h
    exact h
  have hadj : fig10Dom.digraph.Adj (g (0 : Fin 2)) (g (1 : Fin 2)) :=
    g.hom.map_rel (show fig10Cod.digraph.Adj (0 : Fin 2) (1 : Fin 2) from ⟨rfl, rfl⟩)
  rw [hinv 0, hinv 1] at hadj
  exact hadj

private theorem bijective_of_isIso {C : Type*} [Category* C] {FC : C → C → Type*}
    {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {X Y : C} (f : X ⟶ Y) [IsIso f] : Function.Bijective f := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨inv f y, ?_⟩⟩
  · have hx : inv f (f x) = x := by
      have h := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x
      rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    have hy : inv f (f y) = y := by
      have h := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) y
      rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    rw [← hx, ← hy, hxy]
  · have h := ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y
    rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h

/-- A morphism `f : X ⟶ Y` in `Gph` is an isomorphism iff it is bijective and both preserves and
reflects arcs. -/
theorem gph_isIso_iff {X Y : Gph.{u}} (f : X ⟶ Y) :
    IsIso f ↔
      Function.Bijective f ∧ ∀ p q : X, X.digraph.Adj p q ↔ Y.digraph.Adj (f p) (f q) := by
  constructor
  · intro hiso
    refine ⟨bijective_of_isIso f, fun p q ↦ ⟨fun h ↦ f.hom.map_rel h, fun h ↦ ?_⟩⟩
    have hinv : X.digraph.Adj ((inv f) (f p)) ((inv f) (f q)) := (inv f).hom.map_rel h
    have hp : (inv f) (f p) = p := by
      have h1 := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) p
      change inv f (f p) = p at h1; exact h1
    have hq : (inv f) (f q) = q := by
      have h2 := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) q
      change inv f (f q) = q at h2; exact h2
    rwa [hp, hq] at hinv
  · rintro ⟨hbij, hiff⟩
    let e := Equiv.ofBijective f hbij
    let gHom : Digraph.Hom Y.digraph X.digraph :=
      ⟨e.symm, fun {y₁ y₂} hy ↦ by
        rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂] at hy
        exact (hiff (e.symm y₁) (e.symm y₂)).mpr hy⟩
    exact ⟨⟨Gph.ofHom gHom, Gph.ext fun x ↦ e.symm_apply_apply x,
      Gph.ext fun y ↦ e.apply_symm_apply y⟩⟩

/-- Equivalence between `Gph` isomorphisms `X ≅ Y` and digraph isomorphisms `X.digraph.Iso
Y.digraph`. -/
def gphIsoEquivDigraphIso {X Y : Gph.{u}} : (X ≅ Y) ≃ X.digraph.Iso Y.digraph where
  toFun e :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := Gph.inv_hom_apply e
      right_inv := Gph.hom_inv_apply e
      map_rel_iff' := @fun p q ↦ ((gph_isIso_iff e.hom).mp e.isIso_hom).2 p q |>.symm }
  invFun φ :=
    { hom := Gph.ofHom ⟨φ, fun h ↦ φ.map_rel_iff.mpr h⟩
      inv := Gph.ofHom ⟨φ.symm, fun h ↦ φ.symm.map_rel_iff.mpr h⟩
      hom_inv_id := Gph.ext fun p ↦ φ.left_inv p
      inv_hom_id := Gph.ext fun q ↦ φ.right_inv q }
  left_inv e := by ext p; rfl
  right_inv φ := by ext p; rfl

/-- Two objects in `Gph` are categorically isomorphic iff their digraphs admit a `Digraph.Iso`. -/
theorem gph_nonempty_iso_iff_digraph_iso {X Y : Gph.{u}} :
    Nonempty (X ≅ Y) ↔ Nonempty (X.digraph.Iso Y.digraph) :=
  ⟨fun ⟨e⟩ ↦ ⟨gphIsoEquivDigraphIso e⟩, fun ⟨φ⟩ ↦ ⟨gphIsoEquivDigraphIso.symm φ⟩⟩

/-- The inverse of a bijective option-preserving map (via `Equiv.ofBijective`) is option
preserving. -/
theorem IsOptionPreserving.inv_isOptionPreserving {V W : Type*} {C : Digraph V} {D : Digraph W}
    {α : V → W} (hα : IsOptionPreserving C D α) (hbij : Function.Bijective α) :
    IsOptionPreserving D C (Equiv.ofBijective α hbij).symm := by
  let e := Equiv.ofBijective α hbij
  intro q
  have hq : D.outNeighborSet q = e '' C.outNeighborSet (e.symm q) := by
    have h := hα (e.symm q)
    change D.outNeighborSet (e (e.symm q)) = e '' C.outNeighborSet (e.symm q) at h
    rwa [e.apply_symm_apply] at h
  rw [hq, Set.image_image]
  have hid : (fun x ↦ e.symm (e x)) = id := funext e.symm_apply_apply
  change C.outNeighborSet (e.symm q) = (fun x ↦ e.symm (e x)) '' C.outNeighborSet (e.symm q)
  rw [hid, Set.image_id]

/-- The inverse `Function.invFun α` of a bijective option-preserving map (with nonempty domain) is
option preserving. -/
theorem IsOptionPreserving.invFun_isOptionPreserving {V W : Type*} [Nonempty V]
    {C : Digraph V} {D : Digraph W} {α : V → W}
    (hα : IsOptionPreserving C D α) (hbij : Function.Bijective α) :
    IsOptionPreserving D C (Function.invFun α) := by
  have heq : Function.invFun α = (Equiv.ofBijective α hbij).symm := by
    funext y
    exact hbij.injective (by
      rw [Function.invFun_eq (hbij.surjective y)]
      exact ((Equiv.ofBijective α hbij).apply_symm_apply y).symm)
  rw [heq]
  exact hα.inv_isOptionPreserving hbij

/-- A morphism in `RGph` is an isomorphism if and only if its underlying map is bijective. -/
theorem rgph_isIso_iff_bijective {R S : RGph.{u}} (f : R ⟶ S) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ bijective_of_isIso f, fun hbij ↦ ?_⟩
  let e := Equiv.ofBijective f hbij
  let g : S ⟶ R := RGph.ofHom ⟨e.symm, f.map_opt.inv_isOptionPreserving hbij⟩
  exact ⟨⟨g, RGph.ext fun p ↦ e.symm_apply_apply p, RGph.ext fun q ↦ e.apply_symm_apply q⟩⟩

/-- A morphism in `GGph` is an isomorphism if and only if its underlying map is bijective. -/
theorem ggph_isIso_iff_bijective {G H : GGph.{u}} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ bijective_of_isIso f, fun hbij ↦ ?_⟩
  let e := Equiv.ofBijective f hbij
  let g : H ⟶ G := GGph.ofHom ⟨e.symm, f.map_opt.inv_isOptionPreserving hbij⟩
  exact ⟨⟨g, GGph.ext fun p ↦ e.symm_apply_apply p, GGph.ext fun q ↦ e.apply_symm_apply q⟩⟩

/-- A morphism in `GGphS` is an isomorphism if and only if its underlying map is bijective. -/
theorem ggphS_isIso_iff_bijective {G H : GGphS.{u}} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ bijective_of_isIso f, fun hbij ↦ ?_⟩
  let e := Equiv.ofBijective f hbij
  have hopt : IsOptionPreserving H.toGamegraph.digraph G.toGamegraph.digraph e.symm :=
    f.map_opt.inv_isOptionPreserving hbij
  have hsrc : IsSourcePreserving H.toGamegraph G.toGamegraph e.symm :=
    (isSourcePreserving_iff_surjective hopt).mpr e.symm.surjective
  let g : H ⟶ G := GGphS.ofHom ⟨e.symm, hopt, hsrc⟩
  exact ⟨⟨g, GGphS.ext fun p ↦ e.symm_apply_apply p, GGphS.ext fun q ↦ e.apply_symm_apply q⟩⟩

/-- A morphism in `RGph` is an isomorphism iff its image in `Gph` is an isomorphism. -/
theorem rgph_isIso_iff_gph_isIso {R S : RGph.{u}} (f : R ⟶ S) :
    IsIso f ↔ IsIso (rgphToGph.map f) :=
  ⟨fun _ ↦ rgphToGph.map_isIso f,
    fun hiso ↦ (rgph_isIso_iff_bijective f).mpr ((gph_isIso_iff _).mp hiso).1⟩

/-- A morphism in `GGph` is an isomorphism iff its image in `Gph` is an isomorphism. -/
theorem ggph_isIso_iff_gph_isIso {G H : GGph.{u}} (f : G ⟶ H) :
    IsIso f ↔ IsIso (rgphToGph.map (ggphToRGph.map f)) :=
  ⟨fun _ ↦ (ggphToRGph ⋙ rgphToGph).map_isIso f,
    fun hiso ↦ (ggph_isIso_iff_bijective f).mpr ((gph_isIso_iff _).mp hiso).1⟩

/-- A morphism in `GGphS` is an isomorphism iff its image in `Gph` is an isomorphism. -/
theorem ggphS_isIso_iff_gph_isIso {G H : GGphS.{u}} (f : G ⟶ H) :
    IsIso f ↔ IsIso (rgphToGph.map (ggphToRGph.map (ggphSToGGph.map f))) :=
  ⟨fun _ ↦ (ggphSToGGph ⋙ ggphToRGph ⋙ rgphToGph).map_isIso f,
    fun hiso ↦ (ggphS_isIso_iff_bijective f).mpr ((gph_isIso_iff _).mp hiso).1⟩

/-- Equivalence between `RGph` isomorphisms `R ≅ S` and digraph isomorphisms `R.digraph.Iso
S.digraph`. -/
def rgphIsoEquivDigraphIso {R S : RGph.{u}} : (R ≅ S) ≃ R.digraph.Iso S.digraph where
  toFun e := gphIsoEquivDigraphIso (rgphToGph.mapIso e)
  invFun φ :=
    { hom := RGph.ofHom ⟨φ, Digraph.Iso.isOptionPreserving φ⟩
      inv := RGph.ofHom ⟨φ.symm, Digraph.Iso.isOptionPreserving φ.symm⟩
      hom_inv_id := RGph.ext fun p ↦ φ.left_inv p
      inv_hom_id := RGph.ext fun q ↦ φ.right_inv q }
  left_inv e := by ext p; rfl
  right_inv φ := by ext p; rfl

/-- Two rulegraphs are isomorphic in `RGph` iff their digraphs admit a `Digraph.Iso`. -/
theorem rgph_nonempty_iso_iff_digraph_iso {R S : RGph.{u}} :
    Nonempty (R ≅ S) ↔ Nonempty (R.digraph.Iso S.digraph) :=
  ⟨fun ⟨e⟩ ↦ ⟨rgphIsoEquivDigraphIso e⟩, fun ⟨φ⟩ ↦ ⟨rgphIsoEquivDigraphIso.symm φ⟩⟩

/-- Equivalence between `GGph` isomorphisms `G ≅ H` and digraph isomorphisms `G.digraph.Iso
H.digraph`. -/
def ggphIsoEquivDigraphIso {G H : GGph.{u}} : (G ≅ H) ≃ G.digraph.Iso H.digraph where
  toFun e := gphIsoEquivDigraphIso ((ggphToRGph ⋙ rgphToGph).mapIso e)
  invFun φ :=
    { hom := GGph.ofHom ⟨φ, Digraph.Iso.isOptionPreserving φ⟩
      inv := GGph.ofHom ⟨φ.symm, Digraph.Iso.isOptionPreserving φ.symm⟩
      hom_inv_id := GGph.ext fun p ↦ φ.left_inv p
      inv_hom_id := GGph.ext fun q ↦ φ.right_inv q }
  left_inv e := by ext p; rfl
  right_inv φ := by ext p; rfl

/-- Two gamegraphs are isomorphic in `GGph` iff their digraphs admit a `Digraph.Iso`. -/
theorem ggph_nonempty_iso_iff_digraph_iso {G H : GGph.{u}} :
    Nonempty (G ≅ H) ↔ Nonempty (G.digraph.Iso H.digraph) :=
  ⟨fun ⟨e⟩ ↦ ⟨ggphIsoEquivDigraphIso e⟩, fun ⟨φ⟩ ↦ ⟨ggphIsoEquivDigraphIso.symm φ⟩⟩

/-- Every `GGph` isomorphism is automatically source preserving. -/
theorem ggph_isIso_isSourcePreserving {G H : GGph.{u}} (f : G ⟶ H) [IsIso f] :
    IsSourcePreserving G H f :=
  (isSourcePreserving_iff_surjective f.map_opt).mpr
    ((ggph_isIso_iff_bijective f).mp inferInstance).surjective

/-- Equivalence between `GGph` isomorphisms `G ≅ H` and `GGphS` isomorphisms
`GGphS.of G ≅ GGphS.of H`. -/
def ggphIsoEquivGGphSIso {G H : GGph.{u}} : (G ≅ H) ≃ (GGphS.of G ≅ GGphS.of H) where
  toFun e :=
    { hom := GGphS.ofHom ⟨e.hom, e.hom.map_opt, ggph_isIso_isSourcePreserving e.hom⟩
      inv := GGphS.ofHom ⟨e.inv, e.inv.map_opt, ggph_isIso_isSourcePreserving e.inv⟩
      hom_inv_id := GGphS.ext fun p ↦ GGph.inv_hom_apply e p
      inv_hom_id := GGphS.ext fun q ↦ GGph.hom_inv_apply e q }
  invFun e := ggphSToGGph.mapIso e
  left_inv e := by ext p; rfl
  right_inv e := by ext p; rfl

/-- Equivalence between `GGphS` isomorphisms `G ≅ H` and digraph isomorphisms
`G.toGamegraph.digraph.Iso H.toGamegraph.digraph`. -/
def ggphSIsoEquivDigraphIso {G H : GGphS.{u}} :
    (G ≅ H) ≃ G.toGamegraph.digraph.Iso H.toGamegraph.digraph :=
  (ggphIsoEquivGGphSIso (G := G.toGamegraph) (H := H.toGamegraph)).symm.trans
    ggphIsoEquivDigraphIso

/-- Two objects in `GGphS` are isomorphic iff their digraphs admit a `Digraph.Iso`. -/
theorem ggphS_nonempty_iso_iff_digraph_iso {G H : GGphS.{u}} :
    Nonempty (G ≅ H) ↔ Nonempty (G.toGamegraph.digraph.Iso H.toGamegraph.digraph) :=
  ⟨fun ⟨e⟩ ↦ ⟨ggphSIsoEquivDigraphIso e⟩, fun ⟨φ⟩ ↦ ⟨ggphSIsoEquivDigraphIso.symm φ⟩⟩

private def gamegraphOfIso {G : Gamegraph.{u}} {S : Rulegraph.{u}}
    (φ : G.digraph.Iso S.digraph) : Gamegraph.{u} where
  toRulegraph := S
  start := φ G.start
  isSource_start := φ.isSource_iff.mpr G.isSource_start
  unique_source s hs := by
    rw [← φ.apply_symm_apply s]
    exact congrArg φ (G.unique_source (φ.symm s) (φ.isSource_iff.mp (by simpa using hs)))
  reachable q := by
    rw [← φ.apply_symm_apply q]
    exact (Digraph.Iso.isOptionPreserving φ).reflTransGen (G.reachable (φ.symm q))

/-- `RGph` is an isomorphism-closed subcategory of `Gph`: any `Gph` object isomorphic to a
rulegraph is a rulegraph, and the isomorphism lifts to `RGph`. -/
theorem rgph_closed_under_iso {R : RGph.{u}} {Y : Gph.{u}} (e : rgphToGph.obj R ≅ Y) :
    ∃ (S : RGph.{u}) (hS : rgphToGph.obj S = Y) (e' : R ≅ S),
      rgphToGph.mapIso e' ≪≫ eqToIso hS = e := by
  rcases Y with ⟨VY, DY⟩
  let φ := gphIsoEquivDigraphIso e
  let S : RGph.{u} := ⟨VY, DY, R.isRulegraph.iso φ⟩
  exact ⟨S, rfl, rgphIsoEquivDigraphIso.symm φ, by ext p; rfl⟩

/-- `GGph` is an isomorphism-closed subcategory of `RGph`: any rulegraph isomorphic to a gamegraph
is a gamegraph, and the isomorphism lifts to `GGph`. -/
theorem ggph_closed_under_iso {G : GGph.{u}} {S : RGph.{u}} (e : ggphToRGph.obj G ≅ S) :
    ∃ (H : GGph.{u}) (hH : ggphToRGph.obj H = S) (e' : G ≅ H),
      ggphToRGph.mapIso e' ≪≫ eqToIso hH = e := by
  let φ := rgphIsoEquivDigraphIso e
  let H : GGph.{u} := gamegraphOfIso φ
  exact ⟨H, rfl, ggphIsoEquivDigraphIso.symm φ, by ext p; rfl⟩

/-- `GGph` is an isomorphism-closed subcategory of `Gph`. -/
theorem ggph_closed_under_gph_iso {G : GGph.{u}} {Y : Gph.{u}}
    (e : (ggphToRGph ⋙ rgphToGph).obj G ≅ Y) :
    ∃ (H : GGph.{u}) (hH : (ggphToRGph ⋙ rgphToGph).obj H = Y) (e' : G ≅ H),
      (ggphToRGph ⋙ rgphToGph).mapIso e' ≪≫ eqToIso hH = e := by
  rcases Y with ⟨VY, DY⟩
  let φ : G.digraph.Iso DY := gphIsoEquivDigraphIso e
  let H : GGph.{u} := gamegraphOfIso (S := ⟨VY, DY, G.isRulegraph.iso φ⟩) φ
  exact ⟨H, rfl, ggphIsoEquivDigraphIso.symm φ, by ext p; rfl⟩

/-- `GGphS` is an isomorphism-closed subcategory of `GGph`. -/
theorem ggphS_closed_under_iso {G : GGphS.{u}} {H : GGph.{u}} (e : ggphSToGGph.obj G ≅ H) :
    ∃ (H' : GGphS.{u}) (hH' : ggphSToGGph.obj H' = H) (e' : G ≅ H'),
      ggphSToGGph.mapIso e' ≪≫ eqToIso hH' = e := by
  let H' : GGphS.{u} := GGphS.of H
  let e' : G ≅ H' :=
    { hom := GGphS.ofHom ⟨e.hom, e.hom.map_opt, ggph_isIso_isSourcePreserving e.hom⟩
      inv := GGphS.ofHom ⟨e.inv, e.inv.map_opt, ggph_isIso_isSourcePreserving e.inv⟩
      hom_inv_id := GGphS.ext fun p ↦ GGph.inv_hom_apply e p
      inv_hom_id := GGphS.ext fun q ↦ GGph.hom_inv_apply e q }
  exact ⟨H', rfl, e', by ext p; rfl⟩

/-- `GGphS` is an isomorphism-closed subcategory of `Gph`. -/
theorem ggphS_closed_under_gph_iso {G : GGphS.{u}} {Y : Gph.{u}}
    (e : (ggphSToGGph ⋙ ggphToRGph ⋙ rgphToGph).obj G ≅ Y) :
    ∃ (H' : GGphS.{u}) (hH' : (ggphSToGGph ⋙ ggphToRGph ⋙ rgphToGph).obj H' = Y) (e' : G ≅ H'),
      (ggphSToGGph ⋙ ggphToRGph ⋙ rgphToGph).mapIso e' ≪≫ eqToIso hH' = e := by
  rcases Y with ⟨VY, DY⟩
  let φ : G.toGamegraph.digraph.Iso DY := gphIsoEquivDigraphIso e
  let H : GGph.{u} := gamegraphOfIso (S := ⟨VY, DY, G.toGamegraph.isRulegraph.iso φ⟩) φ
  let H' : GGphS.{u} := GGphS.of H
  let eG : G.toGamegraph ≅ H := ggphIsoEquivDigraphIso.symm φ
  let e' : G ≅ H' := ggphIsoEquivGGphSIso eG
  exact ⟨H', rfl, e', by ext p; rfl⟩

end Isomorphisms

/-! ### 4. Failure of Schröder–Bernstein in `RGph` -/

section RulegraphSchroederBernsteinFailure

/-- First rulegraph in the Schröder–Bernstein counterexample: disjoint edges `(n, 1) → (n, 0)` on
`ℕ × Fin 2`. -/
def fig11R : RGph.{0} where
  carrier := ℕ × Fin 2
  digraph := ⟨fun u v ↦ u.1 = v.1 ∧ u.2 = 1 ∧ v.2 = 0⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun u ↦ u.2.1)
    fun {u v} ⟨_, hu, hv⟩ ↦ by rw [hu, hv]; decide

/-- Second rulegraph in the Schröder–Bernstein counterexample: disjoint edges `some (n, 1) →
some (n, 0)` together with an isolated position `none`. -/
def fig11S : RGph.{0} where
  carrier := Option (ℕ × Fin 2)
  digraph := ⟨fun u v ↦ ∃ n : ℕ, u = some (n, 1) ∧ v = some (n, 0)⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun | none => 0 | some u => u.2.1)
    fun {u v} ⟨n, hu, hv⟩ ↦ by subst hu hv; exact Nat.zero_lt_one

/-- Injective option-preserving map `fig11R ⟶ fig11S` omitting `none`. -/
def fig11ToS : fig11R ⟶ fig11S :=
  RGph.ofHom
    { toFun := (some : ℕ × Fin 2 → Option (ℕ × Fin 2))
      map_opt := fun ⟨n, b⟩ ↦ by
        ext w
        fin_cases b
        · change (∃ m : ℕ, some (n, (0 : Fin 2)) = some (m, 1) ∧ w = some (m, 0)) ↔
            ∃ q : ℕ × Fin 2, (n = q.1 ∧ (0 : Fin 2) = 1 ∧ q.2 = 0) ∧ some q = w
          simp
        · change (∃ m : ℕ, some (n, (1 : Fin 2)) = some (m, 1) ∧ w = some (m, 0)) ↔
            ∃ q : ℕ × Fin 2, (n = q.1 ∧ (1 : Fin 2) = 1 ∧ q.2 = 0) ∧ some q = w
          constructor
          · rintro ⟨m, hm, rfl⟩
            have hnm : n = m := congrArg Prod.fst (Option.some.inj hm)
            subst hnm
            exact ⟨(n, 0), ⟨rfl, rfl, rfl⟩, rfl⟩
          · rintro ⟨⟨m, b'⟩, ⟨rfl, -, rfl⟩, rfl⟩
            exact ⟨n, rfl, rfl⟩ }

/-- `fig11ToS` is injective. -/
theorem fig11ToS_injective : Function.Injective fig11ToS :=
  Option.some_injective (α := ℕ × Fin 2)

/-- Underlying shift map `fig11S → fig11R` sending `none ↦ (0, 0)` and
`some (n, b) ↦ (n + 1, b)`. -/
def fig11ToRFun : Option (ℕ × Fin 2) → ℕ × Fin 2
  | none => (0, 0)
  | some (n, b) => (n + 1, b)

/-- Injective option-preserving map `fig11S ⟶ fig11R` omitting `(0, 1)`. -/
def fig11ToR : fig11S ⟶ fig11R :=
  RGph.ofHom
    { toFun := fig11ToRFun
      map_opt := fun p ↦ by
        ext ⟨m, c⟩
        change (fig11ToRFun p).1 = m ∧ (fig11ToRFun p).2 = 1 ∧ c = 0 ↔
          ∃ q : Option (ℕ × Fin 2),
            (∃ k : ℕ, p = some (k, 1) ∧ q = some (k, 0)) ∧ fig11ToRFun q = (m, c)
        cases p with
        | none =>
          simp only [fig11ToRFun]
          constructor
          · rintro ⟨-, h, -⟩; exact absurd h (by decide)
          · rintro ⟨_, ⟨_, hn, _⟩, -⟩; cases hn
        | some nb =>
          rcases nb with ⟨n, b⟩
          fin_cases b
          · simp only [fig11ToRFun]
            constructor
            · rintro ⟨-, h, -⟩; exact absurd h (by decide)
            · rintro ⟨_, ⟨k, hk, _⟩, -⟩; cases Option.some.inj hk
          · simp only [fig11ToRFun]
            constructor
            · rintro ⟨rfl, -, rfl⟩
              exact ⟨some (n, 0), ⟨n, rfl, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨k, hk, rfl⟩, hq⟩
              have hnk : n = k := congrArg Prod.fst (Option.some.inj hk)
              subst hnk
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl⟩ }

/-- `fig11ToR` is injective. -/
theorem fig11ToR_injective : Function.Injective fig11ToR := by
  intro u v h
  change fig11ToRFun u = fig11ToRFun v at h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some nb =>
      rcases nb with ⟨n, b⟩
      exact (Nat.succ_ne_zero n (congrArg Prod.fst h).symm).elim
  | some nb₁ =>
    rcases nb₁ with ⟨n₁, b₁⟩
    cases v with
    | none => exact (Nat.succ_ne_zero n₁ (congrArg Prod.fst h)).elim
    | some nb₂ =>
      rcases nb₂ with ⟨n₂, b₂⟩
      rcases Prod.mk.inj h with ⟨hn, rfl⟩
      rw [Nat.succ.inj hn]

/-- `fig11R` and `fig11S` are not isomorphic in `RGph` (since `none` is an isolated vertex in
`fig11S` whereas every vertex of `fig11R` is incident to an arc). -/
theorem fig11R_not_iso_fig11S : IsEmpty (fig11R ≅ fig11S) := by
  refine ⟨fun e ↦ ?_⟩
  let x : ℕ × Fin 2 := e.inv (none : Option (ℕ × Fin 2))
  have hsink_none : fig11S.digraph.IsSink (none : Option (ℕ × Fin 2)) := by
    rintro v ⟨n, hn, -⟩; cases hn
  have hsink_x : fig11R.digraph.IsSink x :=
    (e.inv.map_opt.isSink_iff (none : Option (ℕ × Fin 2))).mpr hsink_none
  have hx2 : x.2 = 0 := by
    have h01 : x.2 = 0 ∨ x.2 = 1 := by omega
    rcases h01 with h0 | h1
    · exact h0
    · exact (hsink_x (x.1, 0) ⟨rfl, h1, rfl⟩).elim
  have hadjR : fig11R.digraph.Adj (x.1, 1) x := ⟨rfl, rfl, hx2⟩
  have hadjS : fig11S.digraph.Adj (e.hom (x.1, 1)) (e.hom x) := e.hom.map_opt.map_adj hadjR
  have hex : e.hom x = (none : Option (ℕ × Fin 2)) :=
    RGph.hom_inv_apply e (none : Option (ℕ × Fin 2))
  rw [hex] at hadjS
  rcases hadjS with ⟨n, -, hnone⟩
  cases hnone

/-- `RGph` does not satisfy the Schröder–Bernstein property. -/
theorem rgph_not_schroeder_bernstein :
    ∃ (R S : RGph.{0}) (α : R ⟶ S) (β : S ⟶ R),
      Function.Injective α ∧ Function.Injective β ∧ IsEmpty (R ≅ S) :=
  ⟨fig11R, fig11S, fig11ToS, fig11ToR, fig11ToS_injective, fig11ToR_injective,
    fig11R_not_iso_fig11S⟩

end RulegraphSchroederBernsteinFailure

/-! ### 5. Bidirectional maps, Schröder–Bernstein in `GGph`, and Erratum #1 counterexample -/

section GamegraphSchroederBernstein

/-- In a rulegraph, passing to a proper subposition strictly decreases formal birthday. -/
theorem Rulegraph.fbd_lt_of_ne_of_isSubposition {R : Rulegraph.{u}} {p q : R}
    (hpq : IsSubposition R.digraph p q) (hne : p ≠ q) : R.fbd q < R.fbd p := by
  cases hpq with
  | refl => exact (hne rfl).elim
  | @tail b _ hpb hbq => exact (R.fbd_lt_of_adj hbq).trans_le (R.fbd_le_of_isSubposition hpb)

private theorem bidirectional_gamegraph_isSourcePreserving_left {G H : Gamegraph.{u}}
    {α : G → H} {β : H → G} (hα : IsOptionPreserving G.digraph H.digraph α)
    (hβ : IsOptionPreserving H.digraph G.digraph β) : IsSourcePreserving G H α := by
  by_contra hnsrc
  have hne : H.start ≠ α G.start := fun h ↦ hnsrc h.symm
  have hlt : H.toRulegraph.fbd (α G.start) < H.toRulegraph.fbd H.start :=
    H.toRulegraph.fbd_lt_of_ne_of_isSubposition (H.reachable (α G.start)) hne
  have hba : G.toRulegraph.fbd (β (α G.start)) = G.toRulegraph.fbd G.start :=
    (hβ.comp hα).fbd_eq G.start
  have hle : G.toRulegraph.fbd (β H.start) ≤ G.toRulegraph.fbd G.start :=
    G.toRulegraph.fbd_le_of_isSubposition (G.reachable (β H.start))
  rw [← hβ.fbd_eq (α G.start), ← hβ.fbd_eq H.start] at hlt
  exact (hlt.trans_le hle).ne hba

/-- If `α : G → H` and `β : H → G` are option-preserving gamegraph maps, then both `α` and `β`
are source preserving. -/
theorem bidirectional_gamegraph_isSourcePreserving {G H : Gamegraph.{u}}
    {α : G → H} {β : H → G} (hα : IsOptionPreserving G.digraph H.digraph α)
    (hβ : IsOptionPreserving H.digraph G.digraph β) :
    IsSourcePreserving G H α ∧ IsSourcePreserving H G β :=
  ⟨bidirectional_gamegraph_isSourcePreserving_left hα hβ,
    bidirectional_gamegraph_isSourcePreserving_left hβ hα⟩

/-- If `α : G → H` and `β : H → G` are option-preserving gamegraph maps, then both `α` and `β`
are surjective. -/
theorem bidirectional_gamegraph_surjective {G H : Gamegraph.{u}}
    {α : G → H} {β : H → G} (hα : IsOptionPreserving G.digraph H.digraph α)
    (hβ : IsOptionPreserving H.digraph G.digraph β) :
    Function.Surjective α ∧ Function.Surjective β := by
  have ⟨hsα, hsβ⟩ := bidirectional_gamegraph_isSourcePreserving hα hβ
  exact ⟨(isSourcePreserving_iff_surjective hα).mp hsα,
    (isSourcePreserving_iff_surjective hβ).mp hsβ⟩

/-- Categorical form: any pair of morphisms `α : G ⟶ H` and `β : H ⟶ G` in `GGph` is both
source preserving and surjective. -/
theorem ggph_bidirectional_isSourcePreserving {G H : GGph.{u}} (α : G ⟶ H) (β : H ⟶ G) :
    IsSourcePreserving G H α ∧ IsSourcePreserving H G β ∧
      Function.Surjective α ∧ Function.Surjective β := by
  have ⟨hsα, hsβ⟩ := bidirectional_gamegraph_isSourcePreserving α.map_opt β.map_opt
  exact ⟨hsα, hsβ, (isSourcePreserving_iff_surjective α.map_opt).mp hsα,
    (isSourcePreserving_iff_surjective β.map_opt).mp hsβ⟩

/-- **Sharp Schröder–Bernstein theorem for `GGph` (left injective)**: if `α : G ⟶ H` and
`β : H ⟶ G` are morphisms in `GGph` and `α` is injective, then `α` is an isomorphism and `G ≅ H`
in both `GGph` and `GGphS`. -/
theorem ggph_schroeder_bernstein_of_injective_left {G H : GGph.{u}}
    (α : G ⟶ H) (β : H ⟶ G) (hinj : Function.Injective α) :
    IsIso α ∧ Nonempty (G ≅ H) ∧ Nonempty (GGphS.of G ≅ GGphS.of H) := by
  have hsurj : Function.Surjective α := (ggph_bidirectional_isSourcePreserving α β).2.2.1
  have hiso : IsIso α := (ggph_isIso_iff_bijective α).mpr ⟨hinj, hsurj⟩
  let e : G ≅ H := asIso α
  exact ⟨hiso, ⟨e⟩, ⟨ggphIsoEquivGGphSIso e⟩⟩

/-- **Sharp Schröder–Bernstein theorem for `GGph` (right injective)**: if `α : G ⟶ H` and
`β : H ⟶ G` are morphisms in `GGph` and `β` is injective, then `β` is an isomorphism and `G ≅ H`
in both `GGph` and `GGphS`. -/
theorem ggph_schroeder_bernstein_of_injective_right {G H : GGph.{u}}
    (α : G ⟶ H) (β : H ⟶ G) (hinj : Function.Injective β) :
    IsIso β ∧ Nonempty (G ≅ H) ∧ Nonempty (GGphS.of G ≅ GGphS.of H) := by
  have ⟨hiso, ⟨e⟩, ⟨eS⟩⟩ := ggph_schroeder_bernstein_of_injective_left β α hinj
  exact ⟨hiso, ⟨e.symm⟩, ⟨eS.symm⟩⟩

/-- **Two-sided Schröder–Bernstein theorem for `GGph`**: if `α : G ⟶ H` and `β : H ⟶ G` are
both injective morphisms in `GGph`, then both `α` and `β` are isomorphisms. -/
theorem ggph_schroeder_bernstein_both {G H : GGph.{u}}
    (α : G ⟶ H) (β : H ⟶ G) (hα : Function.Injective α) (hβ : Function.Injective β) :
    IsIso α ∧ IsIso β :=
  ⟨(ggph_schroeder_bernstein_of_injective_left α β hα).1,
    (ggph_schroeder_bernstein_of_injective_right α β hβ).1⟩

/-- Digraph of the infinite star gamegraph `⋆ω*` on `Option ℕ` with arcs `none → some n`. -/
def starOmegaDigraph : Digraph (Option ℕ) where
  Adj u v := u = none ∧ ∃ n : ℕ, v = some n

/-- Infinite star gamegraph `starOmega` on `Option ℕ` with starting position `none` and terminal
options `some n` for `n : ℕ`. -/
def starOmega : Gamegraph.{0} where
  carrier := Option ℕ
  digraph := starOmegaDigraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun | none => 1 | some _ => 0)
    fun {u v} ⟨hu, n, hv⟩ ↦ by subst hu hv; exact Nat.zero_lt_one
  start := none
  isSource_start _ h := by rcases h with ⟨_, n, h⟩; cases h
  unique_source s hs := by
    cases s with
    | none => rfl
    | some n => exact (hs none ⟨rfl, n, rfl⟩).elim
  reachable p := by
    cases p with
    | none => exact .refl
    | some n => exact .single ⟨rfl, n, rfl⟩

/-- Non-injective surjective shift map on `starOmega`, merging `some 0` and `some 1` at `some 0`
and shifting `some (n + 1) ↦ some n`. -/
def starOmegaShiftFun : Option ℕ → Option ℕ
  | none => none
  | some 0 => some 0
  | some (n + 1) => some n

/-- `starOmegaShiftFun` is option preserving on `starOmega`. -/
theorem starOmegaShiftFun_isOptionPreserving :
    IsOptionPreserving starOmega.digraph starOmega.digraph starOmegaShiftFun := by
  intro p; ext w
  change starOmegaDigraph.Adj (starOmegaShiftFun p) w ↔
    ∃ q : Option ℕ, starOmegaDigraph.Adj p q ∧ starOmegaShiftFun q = w
  cases p with
  | none =>
    simp only [starOmegaShiftFun, starOmegaDigraph]
    constructor
    · rintro ⟨-, m, rfl⟩
      exact ⟨some (m + 1), ⟨trivial, m + 1, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨-, k, rfl⟩, rfl⟩
      cases k with
      | zero => exact ⟨trivial, 0, rfl⟩
      | succ k => exact ⟨trivial, k, rfl⟩
  | some n =>
    cases n with
    | zero =>
      simp only [starOmegaShiftFun, starOmegaDigraph]
      constructor
      · rintro ⟨h, _⟩; cases h
      · rintro ⟨_, ⟨h, _⟩, _⟩; cases h
    | succ n =>
      simp only [starOmegaShiftFun, starOmegaDigraph]
      constructor
      · rintro ⟨h, _⟩; cases h
      · rintro ⟨_, ⟨h, _⟩, _⟩; cases h

/-- `starOmegaShiftFun` is source preserving on `starOmega`. -/
theorem starOmegaShiftFun_isSourcePreserving :
    IsSourcePreserving starOmega starOmega starOmegaShiftFun := rfl

/-- `starOmegaShiftFun` is surjective. -/
theorem starOmegaShiftFun_surjective : Function.Surjective starOmegaShiftFun :=
  (isSourcePreserving_iff_surjective starOmegaShiftFun_isOptionPreserving).mp
    starOmegaShiftFun_isSourcePreserving

/-- `starOmegaShiftFun` is not injective (sending both `some 0` and `some 1` to `some 0`). -/
theorem starOmegaShiftFun_not_injective : ¬ Function.Injective starOmegaShiftFun := by
  intro hinj
  have h01 : (some 0 : Option ℕ) = some 1 :=
    hinj (by rfl : starOmegaShiftFun (some 0) = starOmegaShiftFun (some 1))
  exact absurd h01 (by decide)

/-- The endomorphism `starOmegaShift` in `GGph.{0}` induced by `starOmegaShiftFun`. -/
def starOmegaShift : starOmega ⟶ starOmega :=
  GGph.ofHom ⟨starOmegaShiftFun, starOmegaShiftFun_isOptionPreserving⟩

/-- The endomorphism `starOmegaShiftS` in `GGphS.{0}` induced by `starOmegaShiftFun`. -/
def starOmegaShiftS : GGphS.of starOmega ⟶ GGphS.of starOmega :=
  GGphS.ofHom ⟨starOmegaShiftFun, starOmegaShiftFun_isOptionPreserving,
    starOmegaShiftFun_isSourcePreserving⟩

/-- **Erratum #1 counterexample**: on `starOmega : GGph.{0}`, the pair `(𝟙 starOmega,
starOmegaShift)` consists of mutual option-preserving gamegraph maps where `𝟙 starOmega` is
injective and an isomorphism, while `starOmegaShift` is surjective and source preserving yet neither
injective nor an isomorphism (refuting the line 1039 claim that injectivity of one map forces both
to be isomorphisms). -/
theorem line1039_counterexample :
    ∃ (G H : GGph.{0}) (α : G ⟶ H) (β : H ⟶ G),
      Function.Injective α ∧ IsIso α ∧
      IsSourcePreserving H G β ∧ Function.Surjective β ∧
      ¬ Function.Injective β ∧ ¬ IsIso β := by
  refine ⟨starOmega, starOmega, 𝟙 starOmega, starOmegaShift,
    Function.injective_id, inferInstance,
    starOmegaShiftFun_isSourcePreserving, starOmegaShiftFun_surjective,
    starOmegaShiftFun_not_injective, ?_⟩
  rw [ggph_isIso_iff_bijective]
  intro hbij
  exact starOmegaShiftFun_not_injective hbij.injective

end GamegraphSchroederBernstein

end Papers.arxiv_2312_00650
