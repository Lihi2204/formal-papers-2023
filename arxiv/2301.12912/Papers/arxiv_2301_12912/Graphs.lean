module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Overbeek, Jörg Endrullis, "A PBPO+
   Graph Rewriting Tutorial", arXiv:2301.12912, https://arxiv.org/abs/2301.12912, DOI:
   https://doi.org/10.4204/EPTCS.377.3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Papers.arxiv_2301_12912.CategoryRewriting

/-!
# Unlabeled Directed Multigraphs (`DirGraph`), Limits, Pushout Complements, and Preimages

This module formalizes the category of unlabeled directed multigraphs (Section 1, Preliminaries)
from Overbeek and Endrullis, *"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`), together
with its pullbacks, pushouts, strict initial object, pushout-complement caveats (Section 3), and
preimage pullbacks (Section 4, Exercise 3).

## Main definitions

* `DirGraph`, `DirGraph.Hom`, `Category DirGraph`: directed multigraphs `G = (V, E, s, t)` and
  graph homomorphisms.
* `DirGraph.pbObj`, `DirGraph.poObj`: explicit fibered-product pullback (Remark 2) and gluing
  pushout constructions in `DirGraph`.
* `DirGraph.preimageSubgraph`: the preimage subgraph `l'⁻¹(t_L)` of an injective morphism `t_L`
  along `l'` (Exercise 3).

## Main results

* `DirGraph.mono_iff_injective`, `DirGraph.isIso_iff_bijective`: characterizations of
  monomorphisms and isomorphisms in `DirGraph`.
* `DirGraph.isPullback_iff`, `DirGraph.isPushout_iff`: pullbacks and pushouts in `DirGraph` are
  computed componentwise on vertices and edges.
* `dangling_edge_no_pushoutComplement`: non-existence of pushout complements when a deleted
  vertex has an incident (dangling) edge (Section 3, Caveat 1).
* `non_unique_pushoutComplement_dirGraph`: non-uniqueness of pushout complements for non-monic
  rules in `DirGraph` (Section 3, Caveat 2).
* `unique_pushoutComplement_dirGraph_of_mono`: uniqueness up to isomorphism of pushout complements
  in `DirGraph` when the rule morphism is monic (Section 3, Caveat 2).
* `exercise_3_preimage_iso`: for a pullback of a cospan `L ↣ L' ← K'` with monic `t_L`, the
  pullback object is isomorphic to `l'⁻¹(t_L)` (Section 4, Exercise 3).
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe u

/-- Section 1 (Preliminaries): an unlabeled directed multigraph `G = (V, E, s, t)`. -/
structure DirGraph : Type (u + 1) where
  /-- The type of vertices `V`. -/
  V : Type u
  /-- The type of edges `E`. -/
  E : Type u
  /-- The source map `s : E → V`. -/
  src : E → V
  /-- The target map `t : E → V`. -/
  tgt : E → V

namespace DirGraph

/-- Section 1 (Preliminaries): a graph homomorphism `φ = (φ_V, φ_E) : G → H` preserving source
and target functions. -/
@[ext]
structure Hom (G H : DirGraph.{u}) : Type u where
  /-- Vertex map `φ_V : V_G → V_H`. -/
  toV : G.V → H.V
  /-- Edge map `φ_E : E_G → E_H`. -/
  toE : G.E → H.E
  /-- Source preservation `φ_V ∘ s_G = s_H ∘ φ_E`. -/
  map_src : ∀ e : G.E, toV (G.src e) = H.src (toE e)
  /-- Target preservation `φ_V ∘ t_G = t_H ∘ φ_E`. -/
  map_tgt : ∀ e : G.E, toV (G.tgt e) = H.tgt (toE e)

instance : Category.{u} DirGraph.{u} where
  Hom G H := Hom G H
  id G := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g :=
    ⟨g.toV ∘ f.toV, g.toE ∘ f.toE,
      fun e ↦ by simp only [Function.comp_apply, f.map_src, g.map_src],
      fun e ↦ by simp only [Function.comp_apply, f.map_tgt, g.map_tgt]⟩

/-- Extensionality for morphisms in `DirGraph`. -/
@[ext]
theorem hom_ext {G H : DirGraph.{u}} {f g : G ⟶ H}
    (hV : ∀ v : G.V, f.toV v = g.toV v) (hE : ∀ e : G.E, f.toE e = g.toE e) : f = g :=
  Hom.ext (funext hV) (funext hE)

@[simp]
theorem id_toV (G : DirGraph.{u}) : (𝟙 G : G ⟶ G).toV = id := rfl

@[simp]
theorem id_toE (G : DirGraph.{u}) : (𝟙 G : G ⟶ G).toE = id := rfl

@[simp]
theorem comp_toV {G H K : DirGraph.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).toV = g.toV ∘ f.toV := rfl

@[simp]
theorem comp_toE {G H K : DirGraph.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).toE = g.toE ∘ f.toE := rfl

/-- The empty directed multigraph (0 vertices, 0 edges). -/
@[expose]
def empty : DirGraph.{u} where
  V := PEmpty
  E := PEmpty
  src := PEmpty.elim
  tgt := PEmpty.elim

/-- The single-vertex edgeless graph. -/
@[expose]
def singleVertex : DirGraph.{u} where
  V := PUnit
  E := PEmpty
  src := PEmpty.elim
  tgt := PEmpty.elim

/-- The two-vertex edgeless graph (`ULift false`, `ULift true`). -/
@[expose]
def twoVertices : DirGraph.{u} where
  V := ULift Bool
  E := PEmpty
  src := PEmpty.elim
  tgt := PEmpty.elim

/-- The single directed edge graph `false → true`. -/
@[expose]
def singleEdge : DirGraph.{u} where
  V := ULift Bool
  E := PUnit
  src _ := ULift.up false
  tgt _ := ULift.up true

/-- The unique homomorphism from the empty graph into any graph `G`. -/
@[expose]
def fromEmpty (G : DirGraph.{u}) : empty ⟶ G where
  toV := PEmpty.elim
  toE := PEmpty.elim
  map_src e := PEmpty.elim e
  map_tgt e := PEmpty.elim e

/-- The empty graph is initial in `DirGraph`. -/
def isInitialEmpty : IsInitial empty.{u} :=
  IsInitial.ofUniqueHom fromEmpty fun _ _ ↦ by
    ext x
    · exact PEmpty.elim x
    · exact PEmpty.elim x

instance : HasInitial DirGraph.{u} := isInitialEmpty.hasInitial

instance : HasStrictInitialObjects DirGraph.{u} :=
  hasStrictInitialObjects_of_initial_is_strict fun A f ↦ by
    let eI : (⊥_ DirGraph.{u}) ≅ empty := initialIsInitial.uniqueUpToIso isInitialEmpty
    let g : A ⟶ empty := f ≫ eI.hom
    have hV : IsEmpty A.V := ⟨fun v ↦ PEmpty.elim (g.toV v)⟩
    have hE : IsEmpty A.E := ⟨fun e ↦ PEmpty.elim (g.toE e)⟩
    let inv : (⊥_ DirGraph.{u}) ⟶ A := initial.to A
    refine ⟨⟨inv, ?_, initial.hom_ext _ _⟩⟩
    ext x
    · exact hV.elim x
    · exact hE.elim x

/-- A graph homomorphism is a monomorphism in `DirGraph` iff both its vertex and edge maps are
injective. -/
theorem mono_iff_injective {G H : DirGraph.{u}} (f : G ⟶ H) :
    Mono f ↔ Function.Injective f.toV ∧ Function.Injective f.toE := by
  constructor
  · intro hf
    have hV : Function.Injective f.toV := by
      intro v₁ v₂ hv
      let g₁ : singleVertex ⟶ G :=
        ⟨fun _ ↦ v₁, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
      let g₂ : singleVertex ⟶ G :=
        ⟨fun _ ↦ v₂, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
      have hcomp : g₁ ≫ f = g₂ ≫ f := by
        ext x
        · exact hv
        · exact PEmpty.elim x
      exact congrFun (congrArg Hom.toV ((cancel_mono f).mp hcomp)) PUnit.unit
    refine ⟨hV, fun e₁ e₂ he ↦ ?_⟩
    have hsrc : G.src e₁ = G.src e₂ := hV (by rw [f.map_src, f.map_src, he])
    have htgt : G.tgt e₁ = G.tgt e₂ := hV (by rw [f.map_tgt, f.map_tgt, he])
    let k₁ : singleEdge ⟶ G :=
      ⟨fun b ↦ if b.down then G.tgt e₁ else G.src e₁, fun _ ↦ e₁,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let k₂ : singleEdge ⟶ G :=
      ⟨fun b ↦ if b.down then G.tgt e₂ else G.src e₂, fun _ ↦ e₂,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcomp : k₁ ≫ f = k₂ ≫ f := by
      ext x
      · cases x with
        | up b =>
          cases b
          · exact congrArg f.toV hsrc
          · exact congrArg f.toV htgt
      · exact he
    exact congrFun (congrArg Hom.toE ((cancel_mono f).mp hcomp)) PUnit.unit
  · rintro ⟨hV, hE⟩
    refine ⟨fun {Z} g₁ g₂ hcomp ↦ ?_⟩
    ext x
    · exact hV (congrFun (congrArg Hom.toV hcomp) x)
    · exact hE (congrFun (congrArg Hom.toE hcomp) x)

/-- Build an isomorphism in `DirGraph` from vertex and edge equivalences preserving endpoints. -/
def isoOfEquiv {G H : DirGraph.{u}} (eV : G.V ≃ H.V) (eE : G.E ≃ H.E)
    (hsrc : ∀ e : G.E, eV (G.src e) = H.src (eE e))
    (htgt : ∀ e : G.E, eV (G.tgt e) = H.tgt (eE e)) : G ≅ H where
  hom := ⟨eV, eE, hsrc, htgt⟩
  inv := ⟨eV.symm, eE.symm,
    fun e ↦ by
      apply eV.injective
      rw [eV.apply_symm_apply, hsrc, eE.apply_symm_apply],
    fun e ↦ by
      apply eV.injective
      rw [eV.apply_symm_apply, htgt, eE.apply_symm_apply]⟩
  hom_inv_id := by
    ext x
    · exact eV.symm_apply_apply x
    · exact eE.symm_apply_apply x
  inv_hom_id := by
    ext x
    · exact eV.apply_symm_apply x
    · exact eE.apply_symm_apply x

/-- A graph homomorphism is an isomorphism in `DirGraph` iff both its vertex and edge maps are
bijective. -/
theorem isIso_iff_bijective {G H : DirGraph.{u}} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective f.toV ∧ Function.Bijective f.toE := by
  constructor
  · intro hf
    let g : H ⟶ G := inv f
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Function.HasLeftInverse.injective
        ⟨g.toV, fun v ↦ congrFun (congrArg Hom.toV (IsIso.hom_inv_id f)) v⟩
    · exact Function.HasRightInverse.surjective
        ⟨g.toV, fun v ↦ congrFun (congrArg Hom.toV (IsIso.inv_hom_id f)) v⟩
    · exact Function.HasLeftInverse.injective
        ⟨g.toE, fun e ↦ congrFun (congrArg Hom.toE (IsIso.hom_inv_id f)) e⟩
    · exact Function.HasRightInverse.surjective
        ⟨g.toE, fun e ↦ congrFun (congrArg Hom.toE (IsIso.inv_hom_id f)) e⟩
  · rintro ⟨hV, hE⟩
    let eV := Equiv.ofBijective f.toV hV
    let eE := Equiv.ofBijective f.toE hE
    let e := isoOfEquiv eV eE f.map_src f.map_tgt
    have hEq : f = e.hom := rfl
    rw [hEq]
    infer_instance

section Pullbacks

/-- Remark 2 (Fibered Product): the explicit pullback graph of a cospan `X → Z ← Y` in
`DirGraph`, obtained by taking fibered products of vertices and edges independently. -/
@[expose]
def pbObj {X Y Z : DirGraph.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : DirGraph.{u} where
  V := { p : X.V × Y.V // f.toV p.1 = g.toV p.2 }
  E := { p : X.E × Y.E // f.toE p.1 = g.toE p.2 }
  src e := ⟨(X.src e.1.1, Y.src e.1.2), by rw [f.map_src, g.map_src, e.2]⟩
  tgt e := ⟨(X.tgt e.1.1, Y.tgt e.1.2), by rw [f.map_tgt, g.map_tgt, e.2]⟩

/-- First projection from `pbObj f g`. -/
@[expose]
def pbFst {X Y Z : DirGraph.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : pbObj f g ⟶ X where
  toV p := p.1.1
  toE p := p.1.1
  map_src _ := rfl
  map_tgt _ := rfl

/-- Second projection from `pbObj f g`. -/
@[expose]
def pbSnd {X Y Z : DirGraph.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : pbObj f g ⟶ Y where
  toV p := p.1.2
  toE p := p.1.2
  map_src _ := rfl
  map_tgt _ := rfl

/-- The explicit fibered product `pbObj f g` is a pullback in `DirGraph`. -/
theorem isPullback_pbObj {X Y Z : DirGraph.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pbFst f g) (pbSnd f g) f g := by
  rw [isPullback_iff_universal]
  refine ⟨?_, fun {W} a b hw ↦ ?_⟩
  · ext x
    · exact x.2
    · exact x.2
  · let u : W ⟶ pbObj f g :=
      ⟨fun v ↦ ⟨(a.toV v, b.toV v), congrFun (congrArg Hom.toV hw) v⟩,
       fun e ↦ ⟨(a.toE e, b.toE e), congrFun (congrArg Hom.toE hw) e⟩,
       fun e ↦ Subtype.ext (Prod.ext (a.map_src e) (b.map_src e)),
       fun e ↦ Subtype.ext (Prod.ext (a.map_tgt e) (b.map_tgt e))⟩
    refine ⟨u, ⟨rfl, rfl⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    ext x
    · exact Subtype.ext (Prod.ext (congrFun (congrArg Hom.toV hy₁) x)
        (congrFun (congrArg Hom.toV hy₂) x))
    · exact Subtype.ext (Prod.ext (congrFun (congrArg Hom.toE hy₁) x)
        (congrFun (congrArg Hom.toE hy₂) x))

instance {X Y Z : DirGraph.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  (isPullback_pbObj f g).hasPullback

instance : HasPullbacks DirGraph.{u} :=
  hasPullbacks_of_hasLimit_cospan DirGraph.{u}

/-- A commuting square in `DirGraph` is a pullback iff its vertex and edge components are
pullback squares in `Type u`. -/
theorem isPullback_iff {P X Y Z : DirGraph.{u}}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g ↔
      IsPullback (TypeCat.ofHom fst.toV) (TypeCat.ofHom snd.toV)
        (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV) ∧
      IsPullback (TypeCat.ofHom fst.toE) (TypeCat.ofHom snd.toE)
        (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE) := by
  constructor
  · intro h
    let e : P ≅ pbObj f g := h.isoIsPullback _ _ (isPullback_pbObj f g)
    have hVbi : Function.Bijective e.hom.toV := ((isIso_iff_bijective e.hom).mp inferInstance).1
    have hEbi : Function.Bijective e.hom.toE := ((isIso_iff_bijective e.hom).mp inferInstance).2
    have hfstV : ∀ p, (e.hom.toV p).1.1 = fst.toV p :=
      fun p ↦ congrFun (congrArg Hom.toV (h.isoIsPullback_hom_fst _ _ (isPullback_pbObj f g))) p
    have hsndV : ∀ p, (e.hom.toV p).1.2 = snd.toV p :=
      fun p ↦ congrFun (congrArg Hom.toV (h.isoIsPullback_hom_snd _ _ (isPullback_pbObj f g))) p
    have hfstE : ∀ p, (e.hom.toE p).1.1 = fst.toE p :=
      fun p ↦ congrFun (congrArg Hom.toE (h.isoIsPullback_hom_fst _ _ (isPullback_pbObj f g))) p
    have hsndE : ∀ p, (e.hom.toE p).1.2 = snd.toE p :=
      fun p ↦ congrFun (congrArg Hom.toE (h.isoIsPullback_hom_snd _ _ (isPullback_pbObj f g))) p
    refine ⟨?_, ?_⟩
    · rw [Types.isPullback_iff]
      refine ⟨by ext p; exact congrFun (congrArg Hom.toV h.w) p,
        fun x₁ y₁ ⟨h₁, h₂⟩ ↦ hVbi.1 (Subtype.ext (Prod.ext
          (by rw [hfstV, hfstV]; simpa only [TypeCat.ofHom_apply] using h₁)
          (by rw [hsndV, hsndV]; simpa only [TypeCat.ofHom_apply] using h₂))),
        fun x₂ x₃ hx ↦ ?_⟩
      obtain ⟨p, hp⟩ := hVbi.2 ⟨(x₂, x₃), hx⟩
      refine ⟨p, ?_, ?_⟩
      · simp only [TypeCat.ofHom_apply, ← hfstV, hp]
      · simp only [TypeCat.ofHom_apply, ← hsndV, hp]
    · rw [Types.isPullback_iff]
      refine ⟨by ext p; exact congrFun (congrArg Hom.toE h.w) p,
        fun x₁ y₁ ⟨h₁, h₂⟩ ↦ hEbi.1 (Subtype.ext (Prod.ext
          (by rw [hfstE, hfstE]; simpa only [TypeCat.ofHom_apply] using h₁)
          (by rw [hsndE, hsndE]; simpa only [TypeCat.ofHom_apply] using h₂))),
        fun x₂ x₃ hx ↦ ?_⟩
      obtain ⟨p, hp⟩ := hEbi.2 ⟨(x₂, x₃), hx⟩
      refine ⟨p, ?_, ?_⟩
      · simp only [TypeCat.ofHom_apply, ← hfstE, hp]
      · simp only [TypeCat.ofHom_apply, ← hsndE, hp]
  · rintro ⟨hV, hE⟩
    rw [isPullback_iff_universal]
    refine ⟨by
        ext x
        · simpa only [comp_toV, Function.comp_apply, ConcreteCategory.comp_apply,
            TypeCat.ofHom_apply] using ConcreteCategory.congr_hom hV.w x
        · simpa only [comp_toE, Function.comp_apply, ConcreteCategory.comp_apply,
            TypeCat.ofHom_apply] using ConcreteCategory.congr_hom hE.w x,
      fun {W} a b hw ↦ ?_⟩
    have hwV : TypeCat.ofHom a.toV ≫ TypeCat.ofHom f.toV =
        TypeCat.ofHom b.toV ≫ TypeCat.ofHom g.toV := by
      ext v
      exact congrFun (congrArg Hom.toV hw) v
    have hwE : TypeCat.ofHom a.toE ≫ TypeCat.ofHom f.toE =
        TypeCat.ofHom b.toE ≫ TypeCat.ofHom g.toE := by
      ext e
      exact congrFun (congrArg Hom.toE hw) e
    let uV : W.V ⟶ P.V := hV.lift (TypeCat.ofHom a.toV) (TypeCat.ofHom b.toV) hwV
    let uE : W.E ⟶ P.E := hE.lift (TypeCat.ofHom a.toE) (TypeCat.ofHom b.toE) hwE
    have huV_fst : ∀ v, fst.toV (uV v) = a.toV v :=
      fun v ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hV.lift_fst _ _ hwV) v
    have huV_snd : ∀ v, snd.toV (uV v) = b.toV v :=
      fun v ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hV.lift_snd _ _ hwV) v
    have huE_fst : ∀ e, fst.toE (uE e) = a.toE e :=
      fun e ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hE.lift_fst _ _ hwE) e
    have huE_snd : ∀ e, snd.toE (uE e) = b.toE e :=
      fun e ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hE.lift_snd _ _ hwE) e
    let u : W ⟶ P :=
      ⟨uV, uE,
        fun e ↦ Types.ext_of_isPullback hV
          (by simp only [TypeCat.ofHom_apply, huV_fst, fst.map_src, huE_fst, a.map_src])
          (by simp only [TypeCat.ofHom_apply, huV_snd, snd.map_src, huE_snd, b.map_src]),
        fun e ↦ Types.ext_of_isPullback hV
          (by simp only [TypeCat.ofHom_apply, huV_fst, fst.map_tgt, huE_fst, a.map_tgt])
          (by simp only [TypeCat.ofHom_apply, huV_snd, snd.map_tgt, huE_snd, b.map_tgt])⟩
    refine ⟨u, ⟨hom_ext huV_fst huE_fst, hom_ext huV_snd huE_snd⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    ext x
    · exact Types.ext_of_isPullback hV
        (by
          have h1 : fst.toV (y.toV x) = a.toV x := congrFun (congrArg Hom.toV hy₁) x
          simp only [TypeCat.ofHom_apply, h1, u, huV_fst])
        (by
          have h2 : snd.toV (y.toV x) = b.toV x := congrFun (congrArg Hom.toV hy₂) x
          simp only [TypeCat.ofHom_apply, h2, u, huV_snd])
    · exact Types.ext_of_isPullback hE
        (by
          have h1 : fst.toE (y.toE x) = a.toE x := congrFun (congrArg Hom.toE hy₁) x
          simp only [TypeCat.ofHom_apply, h1, u, huE_fst])
        (by
          have h2 : snd.toE (y.toE x) = b.toE x := congrFun (congrArg Hom.toE hy₂) x
          simp only [TypeCat.ofHom_apply, h2, u, huE_snd])

end Pullbacks

section Pushouts

/-- Explicit gluing pushout of a span `X ← S → Y` in `DirGraph`, built componentwise from
`CategoryTheory.Limits.Types.Pushout`. -/
@[expose]
def poObj {S X Y : DirGraph.{u}} (f : S ⟶ X) (g : S ⟶ Y) : DirGraph.{u} where
  V := Types.Pushout (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
  E := Types.Pushout (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE)
  src := Quot.lift
    (Sum.elim (fun e ↦ Types.Pushout.inl (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV) (X.src e))
      (fun e ↦ Types.Pushout.inr (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV) (Y.src e)))
    (by
      intro a b hab
      cases hab with
      | inl_inr s =>
        dsimp
        rw [← f.map_src, ← g.map_src]
        exact ConcreteCategory.congr_hom
          (Types.Pushout.condition (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)) (S.src s))
  tgt := Quot.lift
    (Sum.elim (fun e ↦ Types.Pushout.inl (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV) (X.tgt e))
      (fun e ↦ Types.Pushout.inr (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV) (Y.tgt e)))
    (by
      intro a b hab
      cases hab with
      | inl_inr s =>
        dsimp
        rw [← f.map_tgt, ← g.map_tgt]
        exact ConcreteCategory.congr_hom
          (Types.Pushout.condition (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)) (S.tgt s))

/-- Left coprojection into `poObj f g`. -/
@[expose]
def poInl {S X Y : DirGraph.{u}} (f : S ⟶ X) (g : S ⟶ Y) : X ⟶ poObj f g where
  toV := Types.Pushout.inl (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
  toE := Types.Pushout.inl (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE)
  map_src _ := rfl
  map_tgt _ := rfl

/-- Right coprojection into `poObj f g`. -/
@[expose]
def poInr {S X Y : DirGraph.{u}} (f : S ⟶ X) (g : S ⟶ Y) : Y ⟶ poObj f g where
  toV := Types.Pushout.inr (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
  toE := Types.Pushout.inr (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE)
  map_src _ := rfl
  map_tgt _ := rfl

/-- The explicit gluing graph `poObj f g` is a pushout in `DirGraph`. -/
theorem isPushout_poObj {S X Y : DirGraph.{u}} (f : S ⟶ X) (g : S ⟶ Y) :
    IsPushout f g (poInl f g) (poInr f g) := by
  have hV : IsPushout (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
      (TypeCat.ofHom (poInl f g).toV) (TypeCat.ofHom (poInr f g).toV) :=
    IsPushout.of_isColimit (Types.Pushout.isColimitCocone (TypeCat.ofHom f.toV)
      (TypeCat.ofHom g.toV))
  have hE : IsPushout (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE)
      (TypeCat.ofHom (poInl f g).toE) (TypeCat.ofHom (poInr f g).toE) :=
    IsPushout.of_isColimit (Types.Pushout.isColimitCocone (TypeCat.ofHom f.toE)
      (TypeCat.ofHom g.toE))
  rw [isPushout_iff_universal]
  refine ⟨by
      ext x
      · simpa only [comp_toV, Function.comp_apply, ConcreteCategory.comp_apply,
          TypeCat.ofHom_apply] using ConcreteCategory.congr_hom hV.w x
      · simpa only [comp_toE, Function.comp_apply, ConcreteCategory.comp_apply,
          TypeCat.ofHom_apply] using ConcreteCategory.congr_hom hE.w x,
    fun {W} a b hw ↦ ?_⟩
  have hwV : TypeCat.ofHom f.toV ≫ TypeCat.ofHom a.toV =
      TypeCat.ofHom g.toV ≫ TypeCat.ofHom b.toV := by
    ext v
    exact congrFun (congrArg Hom.toV hw) v
  have hwE : TypeCat.ofHom f.toE ≫ TypeCat.ofHom a.toE =
      TypeCat.ofHom g.toE ≫ TypeCat.ofHom b.toE := by
    ext e
    exact congrFun (congrArg Hom.toE hw) e
  let dV : (poObj f g).V ⟶ W.V := hV.desc (TypeCat.ofHom a.toV) (TypeCat.ofHom b.toV) hwV
  let dE : (poObj f g).E ⟶ W.E := hE.desc (TypeCat.ofHom a.toE) (TypeCat.ofHom b.toE) hwE
  have hdV_inl : ∀ x, dV ((poInl f g).toV x) = a.toV x :=
    fun x ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom (hV.inl_desc _ _ hwV) x
  have hdV_inr : ∀ y, dV ((poInr f g).toV y) = b.toV y :=
    fun y ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom (hV.inr_desc _ _ hwV) y
  have hdE_inl : ∀ x, dE ((poInl f g).toE x) = a.toE x :=
    fun x ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom (hE.inl_desc _ _ hwE) x
  have hdE_inr : ∀ y, dE ((poInr f g).toE y) = b.toE y :=
    fun y ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom (hE.inr_desc _ _ hwE) y
  let d : poObj f g ⟶ W :=
    ⟨dV, dE,
      fun e ↦ by
        rcases Types.eq_or_eq_of_isPushout hE e with ⟨eX, rfl⟩ | ⟨eY, rfl⟩
        · change dV ((poObj f g).src ((poInl f g).toE eX)) = W.src (dE ((poInl f g).toE eX))
          rw [← (poInl f g).map_src, hdV_inl, hdE_inl, a.map_src]
        · change dV ((poObj f g).src ((poInr f g).toE eY)) = W.src (dE ((poInr f g).toE eY))
          rw [← (poInr f g).map_src, hdV_inr, hdE_inr, b.map_src],
      fun e ↦ by
        rcases Types.eq_or_eq_of_isPushout hE e with ⟨eX, rfl⟩ | ⟨eY, rfl⟩
        · change dV ((poObj f g).tgt ((poInl f g).toE eX)) = W.tgt (dE ((poInl f g).toE eX))
          rw [← (poInl f g).map_tgt, hdV_inl, hdE_inl, a.map_tgt]
        · change dV ((poObj f g).tgt ((poInr f g).toE eY)) = W.tgt (dE ((poInr f g).toE eY))
          rw [← (poInr f g).map_tgt, hdV_inr, hdE_inr, b.map_tgt]⟩
  refine ⟨d, ⟨hom_ext hdV_inl hdE_inl, hom_ext hdV_inr hdE_inr⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  ext x
  · exact ConcreteCategory.congr_hom (hV.hom_ext (k := TypeCat.ofHom y.toV) (l := dV)
      (by ext v; exact (congrFun (congrArg Hom.toV hy₁) v).trans (hdV_inl v).symm)
      (by ext v; exact (congrFun (congrArg Hom.toV hy₂) v).trans (hdV_inr v).symm)) x
  · exact ConcreteCategory.congr_hom (hE.hom_ext (k := TypeCat.ofHom y.toE) (l := dE)
      (by ext e; exact (congrFun (congrArg Hom.toE hy₁) e).trans (hdE_inl e).symm)
      (by ext e; exact (congrFun (congrArg Hom.toE hy₂) e).trans (hdE_inr e).symm)) x

instance {S X Y : DirGraph.{u}} (f : S ⟶ X) (g : S ⟶ Y) : HasColimit (span f g) :=
  (isPushout_poObj f g).hasPushout

instance : HasPushouts DirGraph.{u} :=
  hasPushouts_of_hasColimit_span DirGraph.{u}

/-- A commuting square in `DirGraph` is a pushout iff its vertex and edge components are pushout
squares in `Type u`. -/
theorem isPushout_iff {S X Y P : DirGraph.{u}}
    (f : S ⟶ X) (g : S ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    IsPushout f g inl inr ↔
      IsPushout (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
        (TypeCat.ofHom inl.toV) (TypeCat.ofHom inr.toV) ∧
      IsPushout (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE)
        (TypeCat.ofHom inl.toE) (TypeCat.ofHom inr.toE) := by
  constructor
  · intro h
    let e : poObj f g ≅ P := (isPushout_poObj f g).isoIsPushout _ _ h
    have hVbi : Function.Bijective e.hom.toV := ((isIso_iff_bijective e.hom).mp inferInstance).1
    have hEbi : Function.Bijective e.hom.toE := ((isIso_iff_bijective e.hom).mp inferInstance).2
    let eV : (poObj f g).V ≅ P.V := (Equiv.ofBijective e.hom.toV hVbi).toIso
    let eE : (poObj f g).E ≅ P.E := (Equiv.ofBijective e.hom.toE hEbi).toIso
    have hV₀ : IsPushout (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
        (TypeCat.ofHom (poInl f g).toV) (TypeCat.ofHom (poInr f g).toV) :=
      IsPushout.of_isColimit (Types.Pushout.isColimitCocone (TypeCat.ofHom f.toV)
        (TypeCat.ofHom g.toV))
    have hE₀ : IsPushout (TypeCat.ofHom f.toE) (TypeCat.ofHom g.toE)
        (TypeCat.ofHom (poInl f g).toE) (TypeCat.ofHom (poInr f g).toE) :=
      IsPushout.of_isColimit (Types.Pushout.isColimitCocone (TypeCat.ofHom f.toE)
        (TypeCat.ofHom g.toE))
    refine ⟨?_, ?_⟩
    · refine IsPushout.of_iso hV₀ (Iso.refl _) (Iso.refl _) (Iso.refl _) eV
        (by simp) (by simp) ?_ ?_
      · ext x
        exact congrFun (congrArg Hom.toV ((isPushout_poObj f g).inl_isoIsPushout_hom _ _ h)) x
      · ext y
        exact congrFun (congrArg Hom.toV ((isPushout_poObj f g).inr_isoIsPushout_hom _ _ h)) y
    · refine IsPushout.of_iso hE₀ (Iso.refl _) (Iso.refl _) (Iso.refl _) eE
        (by simp) (by simp) ?_ ?_
      · ext x
        exact congrFun (congrArg Hom.toE ((isPushout_poObj f g).inl_isoIsPushout_hom _ _ h)) x
      · ext y
        exact congrFun (congrArg Hom.toE ((isPushout_poObj f g).inr_isoIsPushout_hom _ _ h)) y
  · rintro ⟨hV, hE⟩
    rw [isPushout_iff_universal]
    refine ⟨by
        ext x
        · simpa only [comp_toV, Function.comp_apply, ConcreteCategory.comp_apply,
            TypeCat.ofHom_apply] using ConcreteCategory.congr_hom hV.w x
        · simpa only [comp_toE, Function.comp_apply, ConcreteCategory.comp_apply,
            TypeCat.ofHom_apply] using ConcreteCategory.congr_hom hE.w x,
      fun {W} a b hw ↦ ?_⟩
    have hwV : TypeCat.ofHom f.toV ≫ TypeCat.ofHom a.toV =
        TypeCat.ofHom g.toV ≫ TypeCat.ofHom b.toV := by
      ext v
      exact congrFun (congrArg Hom.toV hw) v
    have hwE : TypeCat.ofHom f.toE ≫ TypeCat.ofHom a.toE =
        TypeCat.ofHom g.toE ≫ TypeCat.ofHom b.toE := by
      ext e
      exact congrFun (congrArg Hom.toE hw) e
    let dV : P.V ⟶ W.V := hV.desc (TypeCat.ofHom a.toV) (TypeCat.ofHom b.toV) hwV
    let dE : P.E ⟶ W.E := hE.desc (TypeCat.ofHom a.toE) (TypeCat.ofHom b.toE) hwE
    have hdV_inl : ∀ x, dV (inl.toV x) = a.toV x :=
      fun x ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hV.inl_desc _ _ hwV) x
    have hdV_inr : ∀ y, dV (inr.toV y) = b.toV y :=
      fun y ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hV.inr_desc _ _ hwV) y
    have hdE_inl : ∀ x, dE (inl.toE x) = a.toE x :=
      fun x ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hE.inl_desc _ _ hwE) x
    have hdE_inr : ∀ y, dE (inr.toE y) = b.toE y :=
      fun y ↦ by simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
        ConcreteCategory.congr_hom (hE.inr_desc _ _ hwE) y
    let d : P ⟶ W :=
      ⟨dV, dE,
        fun e ↦ by
          rcases Types.eq_or_eq_of_isPushout hE e with ⟨eX, rfl⟩ | ⟨eY, rfl⟩
          · change dV (P.src (inl.toE eX)) = W.src (dE (inl.toE eX))
            rw [← inl.map_src, hdV_inl, hdE_inl, a.map_src]
          · change dV (P.src (inr.toE eY)) = W.src (dE (inr.toE eY))
            rw [← inr.map_src, hdV_inr, hdE_inr, b.map_src],
        fun e ↦ by
          rcases Types.eq_or_eq_of_isPushout hE e with ⟨eX, rfl⟩ | ⟨eY, rfl⟩
          · change dV (P.tgt (inl.toE eX)) = W.tgt (dE (inl.toE eX))
            rw [← inl.map_tgt, hdV_inl, hdE_inl, a.map_tgt]
          · change dV (P.tgt (inr.toE eY)) = W.tgt (dE (inr.toE eY))
            rw [← inr.map_tgt, hdV_inr, hdE_inr, b.map_tgt]⟩
    refine ⟨d, ⟨hom_ext hdV_inl hdE_inl, hom_ext hdV_inr hdE_inr⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    ext x
    · exact ConcreteCategory.congr_hom (hV.hom_ext (k := TypeCat.ofHom y.toV) (l := dV)
        (by ext v; exact (congrFun (congrArg Hom.toV hy₁) v).trans (hdV_inl v).symm)
        (by ext v; exact (congrFun (congrArg Hom.toV hy₂) v).trans (hdV_inr v).symm)) x
    · exact ConcreteCategory.congr_hom (hE.hom_ext (k := TypeCat.ofHom y.toE) (l := dE)
        (by ext e; exact (congrFun (congrArg Hom.toE hy₁) e).trans (hdE_inl e).symm)
        (by ext e; exact (congrFun (congrArg Hom.toE hy₂) e).trans (hdE_inr e).symm)) x

end Pushouts

section Exercise3

/-- Exercise 3 (Computing Preimages): given `tL : L ⟶ L'` and `l' : K' ⟶ L'`, the preimage
subgraph `l'⁻¹(t_L)` of `K'` consisting of vertices and edges mapped into `t_L(L)`. -/
@[expose]
def preimageSubgraph {L L' K' : DirGraph.{u}} (tL : L ⟶ L') (l' : K' ⟶ L') : DirGraph.{u} where
  V := { v : K'.V // l'.toV v ∈ Set.range tL.toV }
  E := { e : K'.E // l'.toE e ∈ Set.range tL.toE }
  src e := ⟨K'.src e.1, by
    rcases e.2 with ⟨e₀, he₀⟩
    exact ⟨L.src e₀, by rw [tL.map_src, he₀, ← l'.map_src]⟩⟩
  tgt e := ⟨K'.tgt e.1, by
    rcases e.2 with ⟨e₀, he₀⟩
    exact ⟨L.tgt e₀, by rw [tL.map_tgt, he₀, ← l'.map_tgt]⟩⟩

/-- Exercise 3 (Section 4): for any cospan `L ↣ L' ← K'` in `DirGraph` with monic `t_L`, the
pullback object `K` of any pullback square `IsPullback l tK tL l'` is isomorphic to the preimage
subgraph `l'⁻¹(t_L)`. -/
theorem exercise_3_preimage_iso {L L' K K' : DirGraph.{u}}
    {l : K ⟶ L} {tK : K ⟶ K'} {tL : L ⟶ L'} {l' : K' ⟶ L'}
    [Mono tL] (hpb : IsPullback l tK tL l') :
    Nonempty (K ≅ preimageSubgraph tL l') := by
  obtain ⟨htLV, htLE⟩ := (mono_iff_injective tL).mp inferInstance
  obtain ⟨hV, hE⟩ := (isPullback_iff l tK tL l').mp hpb
  have hwV : ∀ k : K.V, tL.toV (l.toV k) = l'.toV (tK.toV k) := fun k ↦ by
    simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom hV.w k
  have hwE : ∀ k : K.E, tL.toE (l.toE k) = l'.toE (tK.toE k) := fun k ↦ by
    simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom hE.w k
  have hPreV : Function.Bijective (fun k : K.V ↦
      (⟨tK.toV k, ⟨l.toV k, hwV k⟩⟩ : (preimageSubgraph tL l').V)) := by
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun ⟨v, ⟨u, hu⟩⟩ ↦ ?_⟩
    · have htK : tK.toV k₁ = tK.toV k₂ := congrArg Subtype.val hk
      have hl : l.toV k₁ = l.toV k₂ := htLV (by rw [hwV k₁, hwV k₂, htK])
      exact Types.ext_of_isPullback hV
        (by simpa only [TypeCat.ofHom_apply] using hl)
        (by simpa only [TypeCat.ofHom_apply] using htK)
    · obtain ⟨k, _, hktK⟩ := Types.exists_of_isPullback hV u v hu
      exact ⟨k, Subtype.ext (by simpa only [TypeCat.ofHom_apply] using hktK)⟩
  have hPreE : Function.Bijective (fun k : K.E ↦
      (⟨tK.toE k, ⟨l.toE k, hwE k⟩⟩ : (preimageSubgraph tL l').E)) := by
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun ⟨e, ⟨e₀, he₀⟩⟩ ↦ ?_⟩
    · have htK : tK.toE k₁ = tK.toE k₂ := congrArg Subtype.val hk
      have hl : l.toE k₁ = l.toE k₂ := htLE (by rw [hwE k₁, hwE k₂, htK])
      exact Types.ext_of_isPullback hE
        (by simpa only [TypeCat.ofHom_apply] using hl)
        (by simpa only [TypeCat.ofHom_apply] using htK)
    · obtain ⟨k, _, hktK⟩ := Types.exists_of_isPullback hE e₀ e he₀
      exact ⟨k, Subtype.ext (by simpa only [TypeCat.ofHom_apply] using hktK)⟩
  exact ⟨isoOfEquiv (Equiv.ofBijective _ hPreV) (Equiv.ofBijective _ hPreE)
    (fun e ↦ Subtype.ext (tK.map_src e))
    (fun e ↦ Subtype.ext (tK.map_tgt e))⟩

end Exercise3

end DirGraph

section Section3Caveats

/-- Section 3, Caveat 1 (Existence of Pushout Complements / Dangling Edge Condition):
for the vertex-deleting rule `ρ : ∅ ↣ {a}` and the match `m : {a} ↣ (a → b)`, no pushout
complement exists in `DirGraph`. -/
theorem dangling_edge_no_pushoutComplement :
    let ρ : DirGraph.empty.{u} ⟶ DirGraph.singleVertex.{u} := DirGraph.fromEmpty _
    let m : DirGraph.singleVertex.{u} ⟶ DirGraph.singleEdge.{u} :=
      ⟨fun _ ↦ ULift.up false, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
    Mono ρ ∧ Mono m ∧
      ∀ (H : DirGraph.{u}) (c₁ : DirGraph.empty.{u} ⟶ H) (c₂ : H ⟶ DirGraph.singleEdge.{u}),
        ¬ IsPushoutComplement ρ m c₁ c₂ := by
  intro ρ m
  refine ⟨(DirGraph.mono_iff_injective ρ).mpr ⟨fun x ↦ PEmpty.elim x, fun e ↦ PEmpty.elim e⟩,
    (DirGraph.mono_iff_injective m).mpr ⟨fun _ _ _ ↦ rfl, fun e ↦ PEmpty.elim e⟩,
    fun H c₁ c₂ hpc ↦ ?_⟩
  rw [isPushoutComplement_iff] at hpc
  obtain ⟨hV, hE⟩ := (DirGraph.isPushout_iff ρ c₁ m c₂).mp hpc
  have he : ∃ eH : H.E, c₂.toE eH = PUnit.unit := by
    rcases Types.eq_or_eq_of_isPushout hE PUnit.unit with ⟨eR, _⟩ | ⟨eH, heH⟩
    · exact PEmpty.elim eR
    · exact ⟨eH, by simpa only [TypeCat.ofHom_apply] using heH⟩
  obtain ⟨eH, heH⟩ := he
  have hv : (TypeCat.ofHom m.toV) PUnit.unit = (TypeCat.ofHom c₂.toV) (H.src eH) := by
    simp only [TypeCat.ofHom_apply, c₂.map_src, heH]
    rfl
  have hρV : Function.Injective (TypeCat.ofHom ρ.toV) := fun x ↦ PEmpty.elim x
  obtain ⟨l, _, _⟩ :=
    (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hV.isColimit hρV PUnit.unit (H.src eH)).mp hv
  exact PEmpty.elim l

/-- Section 3, Caveat 2 (Non-Uniqueness of Pushout Complements in `DirGraph`):
for the non-injective rule `ρ : {a, b} → {ab}` and monic match `m = 𝟙 {ab}`, there exist two
non-isomorphic pushout complements `{a, b}` (duplicating) and `{ab}` (non-duplicating). -/
theorem non_unique_pushoutComplement_dirGraph :
    let ρ : DirGraph.twoVertices.{u} ⟶ DirGraph.singleVertex.{u} :=
      ⟨fun _ ↦ PUnit.unit, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
    let m : DirGraph.singleVertex.{u} ⟶ DirGraph.singleVertex.{u} := 𝟙 _
    Mono m ∧
      IsPushoutComplement ρ m (𝟙 DirGraph.twoVertices.{u}) ρ ∧
      IsPushoutComplement ρ m ρ (𝟙 DirGraph.singleVertex.{u}) ∧
      IsEmpty (DirGraph.twoVertices.{u} ≅ DirGraph.singleVertex.{u}) := by
  intro ρ m
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [isPushoutComplement_iff, isPushout_iff_universal]
    refine ⟨by rw [Category.comp_id, Category.id_comp], fun {W} a b hw ↦ ?_⟩
    refine ⟨a, ⟨Category.id_comp _, ?_⟩,
      fun y ⟨hy₁, _⟩ ↦ by dsimp only [m] at hy₁; simpa only [Category.id_comp] using hy₁⟩
    simpa only [Category.id_comp] using hw
  · rw [isPushoutComplement_iff, isPushout_iff_universal]
    refine ⟨rfl, fun {W} a b hw ↦ ?_⟩
    have hab : a = b := by
      ext x
      · exact congrFun (congrArg DirGraph.Hom.toV hw) (ULift.up false)
      · exact PEmpty.elim x
    refine ⟨a, ⟨Category.id_comp _, by rw [Category.id_comp, hab]⟩,
      fun y ⟨hy₁, _⟩ ↦ by dsimp only [m] at hy₁; simpa only [Category.id_comp] using hy₁⟩
  · refine ⟨fun e ↦ ?_⟩
    have hinj := ((DirGraph.isIso_iff_bijective e.hom).mp inferInstance).1.1
    have hEq : ULift.up.{u} false = ULift.up.{u} true :=
      hinj (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    exact Bool.false_ne_true (congrArg ULift.down hEq)

private theorem type_pushoutComplement_unique {L R G H₁ H₂ : Type u}
    {f : L ⟶ R} {m : R ⟶ G} {c₁ : L ⟶ H₁} {c₂ : H₁ ⟶ G} {c₁' : L ⟶ H₂} {c₂' : H₂ ⟶ G}
    (hf : Function.Injective f)
    (h₁ : IsPushout f c₁ m c₂) (h₂ : IsPushout f c₁' m c₂') :
    ∃ e : H₁ ≃ H₂, (∀ x, c₂' (e x) = c₂ x) ∧ (∀ l, e (c₁ l) = c₁' l) := by
  have hc₂ : Function.Injective c₂ :=
    Types.pushoutCocone_inr_injective_of_isColimit h₁.isColimit hf
  have hc₂' : Function.Injective c₂' :=
    Types.pushoutCocone_inr_injective_of_isColimit h₂.isColimit hf
  have hrange_eq : Set.range c₂ = Set.range c₂' := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      rcases Types.eq_or_eq_of_isPushout h₂ (c₂ x) with ⟨r, hr⟩ | ⟨y, hy⟩
      · obtain ⟨l, rfl, _⟩ :=
          (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h₁.isColimit hf r x).mp hr
        exact ⟨c₁' l, (ConcreteCategory.congr_hom h₂.w l).symm.trans hr⟩
      · exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      rcases Types.eq_or_eq_of_isPushout h₁ (c₂' y) with ⟨r, hr⟩ | ⟨x, hx⟩
      · obtain ⟨l, rfl, _⟩ :=
          (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h₂.isColimit hf r y).mp hr
        exact ⟨c₁ l, (ConcreteCategory.congr_hom h₁.w l).symm.trans hr⟩
      · exact ⟨x, hx⟩
  have hmem : ∀ x : H₁, ∃ y : H₂, c₂' y = c₂ x := fun x ↦ by
    have : c₂ x ∈ Set.range c₂' := hrange_eq ▸ ⟨x, rfl⟩
    exact this
  let toFun : H₁ → H₂ := fun x ↦ (hmem x).choose
  have htoFun : ∀ x, c₂' (toFun x) = c₂ x := fun x ↦ (hmem x).choose_spec
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x₁ x₂ hx ↦ hc₂ (by rw [← htoFun x₁, ← htoFun x₂, hx]), fun y ↦ ?_⟩
    have hy : c₂' y ∈ Set.range c₂ := hrange_eq.symm ▸ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hc₂' (by rw [htoFun, hx])⟩
  refine ⟨Equiv.ofBijective toFun hbij, htoFun, fun l ↦ hc₂' ?_⟩
  rw [show (Equiv.ofBijective toFun hbij) (c₁ l) = toFun (c₁ l) from rfl, htoFun]
  exact (ConcreteCategory.congr_hom h₁.w l).symm.trans (ConcreteCategory.congr_hom h₂.w l)

/-- Section 3, Caveat 2 (Uniqueness of Pushout Complements in `DirGraph` for Monic Rules):
in `DirGraph`, if `ρ : L ↣ R` is monic (injective), any two pushout complements of `(ρ, m)` are
isomorphic (compatibly with the pushout square morphisms). -/
theorem unique_pushoutComplement_dirGraph_of_mono {L R G H₁ H₂ : DirGraph.{u}}
    {ρ : L ⟶ R} {m : R ⟶ G} {c₁ : L ⟶ H₁} {c₂ : H₁ ⟶ G} {c₁' : L ⟶ H₂} {c₂' : H₂ ⟶ G}
    [Mono ρ]
    (h₁ : IsPushoutComplement ρ m c₁ c₂) (h₂ : IsPushoutComplement ρ m c₁' c₂') :
    ∃ e : H₁ ≅ H₂, c₁ ≫ e.hom = c₁' ∧ e.hom ≫ c₂' = c₂ := by
  rw [isPushoutComplement_iff] at h₁ h₂
  obtain ⟨hρV, hρE⟩ := (DirGraph.mono_iff_injective ρ).mp inferInstance
  obtain ⟨hV₁, hE₁⟩ := (DirGraph.isPushout_iff ρ c₁ m c₂).mp h₁
  obtain ⟨hV₂, hE₂⟩ := (DirGraph.isPushout_iff ρ c₁' m c₂').mp h₂
  obtain ⟨eV, heV₂, heV₁⟩ := type_pushoutComplement_unique hρV hV₁ hV₂
  obtain ⟨eE, heE₂, heE₁⟩ := type_pushoutComplement_unique hρE hE₁ hE₂
  have hc₂'V : Function.Injective c₂'.toV :=
    Types.pushoutCocone_inr_injective_of_isColimit hV₂.isColimit hρV
  have heV₂' : ∀ x, c₂'.toV (eV x) = c₂.toV x := fun x ↦ by
    simpa only [TypeCat.ofHom_apply] using heV₂ x
  have heV₁' : ∀ l, eV (c₁.toV l) = c₁'.toV l := fun l ↦ by
    simpa only [TypeCat.ofHom_apply] using heV₁ l
  have heE₂' : ∀ x, c₂'.toE (eE x) = c₂.toE x := fun x ↦ by
    simpa only [TypeCat.ofHom_apply] using heE₂ x
  have heE₁' : ∀ l, eE (c₁.toE l) = c₁'.toE l := fun l ↦ by
    simpa only [TypeCat.ofHom_apply] using heE₁ l
  let e : H₁ ≅ H₂ := DirGraph.isoOfEquiv eV eE
    (fun x ↦ hc₂'V (by rw [heV₂', c₂.map_src, c₂'.map_src, heE₂']))
    (fun x ↦ hc₂'V (by rw [heV₂', c₂.map_tgt, c₂'.map_tgt, heE₂']))
  refine ⟨e, ?_, ?_⟩
  · ext x
    · exact heV₁' x
    · exact heE₁' x
  · ext x
    · exact heV₂' x
    · exact heE₂' x

end Section3Caveats

end Papers.arxiv_2301_12912
