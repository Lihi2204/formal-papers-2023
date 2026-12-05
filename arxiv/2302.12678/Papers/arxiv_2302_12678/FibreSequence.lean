module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarl G. Taxerås Flaten, "Formalising Yoneda
   Ext in Univalent Foundations", arXiv:2302.12678 (v1), https://arxiv.org/abs/2302.12678v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Groupoid.HomotopyFiber

/-!
# Fibre Sequences of Groupoids and the Six-Term Exact Sequence

This module recalls pointed groupoids, homotopy fibres, fibre sequences of groupoids (modeling
$1$-types), and the induced six-term exact sequence of homotopy groups and pointed sets from
`PaperLib.CategoryTheory.Groupoid.HomotopyFiber` into `Papers.arxiv_2302_12678`, corresponding
to Section 4 of Jarl G. Taxerås Flaten,
*Formalising Yoneda Ext in Univalent Foundations* (`arXiv:2302.12678v1`).

## Main declarations

* `Papers.arxiv_2302_12678.PointedGroupoid` and `Papers.arxiv_2302_12678.PointedFunctor`:
  pointed groupoids and basepoint-preserving functors.
* `Papers.arxiv_2302_12678.HomotopyFiber`, `Papers.arxiv_2302_12678.HomotopyFiberHom`, and
  `Papers.arxiv_2302_12678.cxfib`: homotopy fibres of groupoid functors and comparison functors.
* `Papers.arxiv_2302_12678.IsFibreSequence`: fibre sequences of pointed groupoids.
* `Papers.arxiv_2302_12678.pi1`, `Papers.arxiv_2302_12678.pi0`,
  `Papers.arxiv_2302_12678.pi1Map`, `Papers.arxiv_2302_12678.pi0Map`, and
  `Papers.arxiv_2302_12678.connectingPi1Pi0`: fundamental groups, connected components, and the
  connecting map `π₁(B) → π₀(F)`.
* Six-term exact sequence: `pi1Map_injective_of_fibreSequence`, `range_pi1Map_eq_ker_pi1Map`,
  `connectingPi1Pi0_fibreSequence_eq_pt_iff`, `pi0Map_eq_pt_iff_mem_range_connectingPi1Pi0`, and
  `pi0Map_eq_pt_iff_mem_range_pi0Map`.

## Source correspondence

* Section 4, lines 626–630 of `yext.tex` (`arXiv:2302.12678v1`):
  definition of fibre sequences (`cxfib`, `IsFibreSequence`) and the induced six-term exact
  sequence (`1 → π₁(F) → π₁(E) → π₁(B) → π₀(F) → π₀(E) → π₀(B)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

export CategoryTheory (PointedGroupoid)

/-- Construct a `PointedGroupoid` from a groupoid and basepoint. -/
abbrev PointedGroupoid.of (C : Type u) [Groupoid.{v} C] (pt : C) : PointedGroupoid.{u, v} :=
  CategoryTheory.PointedGroupoid.of C pt

/-- Pointed functor between pointed groupoids (recalled from `CategoryTheory.PointedFunctor`). -/
abbrev PointedFunctor (F : CategoryTheory.PointedGroupoid.{u₁, v₁})
    (E : CategoryTheory.PointedGroupoid.{u₂, v₂}) :=
  CategoryTheory.PointedFunctor F E

/-- Identity pointed functor on a pointed groupoid. -/
abbrev PointedFunctor.id (X : CategoryTheory.PointedGroupoid.{u, v}) : PointedFunctor X X :=
  CategoryTheory.PointedFunctor.id X

/-- Composition of pointed functors. -/
abbrev PointedFunctor.comp {X : CategoryTheory.PointedGroupoid.{u₁, v₁}}
    {Y : CategoryTheory.PointedGroupoid.{u₂, v₂}} {Z : CategoryTheory.PointedGroupoid.{u₃, v₃}}
    (f : PointedFunctor X Y) (g : PointedFunctor Y Z) :
    PointedFunctor X Z :=
  CategoryTheory.PointedFunctor.comp f g

/-- Homotopy fibre of a functor `p : E ⥤ B` over `b₀ : B`. -/
abbrev HomotopyFiber {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    (p : E ⥤ B) (b₀ : B) :=
  CategoryTheory.HomotopyFiber p b₀

/-- Morphism in the homotopy fibre `HomotopyFiber p b₀`. -/
abbrev HomotopyFiberHom {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    {p : E ⥤ B} {b₀ : B} (x y : HomotopyFiber p b₀) :=
  CategoryTheory.HomotopyFiberHom x y

/-- Extensionality for morphisms in `HomotopyFiber p b₀`. -/
theorem HomotopyFiber.hom_ext {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    {p : E ⥤ B} {b₀ : B} {x y : HomotopyFiber p b₀} {f g : x ⟶ y}
    (h : f.hom = g.hom) : f = g :=
  CategoryTheory.HomotopyFiber.hom_ext h

/-- Construct an isomorphism in `HomotopyFiber p b₀` from a compatible isomorphism in `E`. -/
abbrev HomotopyFiber.isoMk {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    {p : E ⥤ B} {b₀ : B} {x y : HomotopyFiber p b₀} (e : x.obj ≅ y.obj)
    (he : p.map e.hom ≫ y.iso.hom = x.iso.hom := by cat_disch) : x ≅ y :=
  CategoryTheory.HomotopyFiber.isoMk e he

/-- Canonical basepoint of `HomotopyFiber p.toFunctor B.pt`. -/
abbrev HomotopyFiber.pt {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    (p : PointedFunctor E B) : HomotopyFiber p.toFunctor B.pt :=
  CategoryTheory.HomotopyFiber.pt p

/-- Pointed groupoid structure on `HomotopyFiber p.toFunctor B.pt`. -/
abbrev HomotopyFiber.pointed {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    (p : PointedFunctor E B) : PointedGroupoid :=
  CategoryTheory.HomotopyFiber.pointed p

/-- Comparison functor `cxfib i p η : F.carrier ⥤ HomotopyFiber p.toFunctor B.pt`. -/
abbrev cxfib {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
    {B : PointedGroupoid.{u₃, v₃}} (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt) :=
  CategoryTheory.cxfib i p η

/-- Fibre sequence predicate for composable pointed functors `i : F ⥤ E` and `p : E ⥤ B`. -/
abbrev IsFibreSequence {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
    {B : PointedGroupoid.{u₃, v₃}} (i : PointedFunctor F E) (p : PointedFunctor E B) : Prop :=
  CategoryTheory.IsFibreSequence i p

/-- Construct `IsFibreSequence i p` from a pointed trivialization `η` and equivalence proof. -/
theorem IsFibreSequence.ofEquivalence {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
    {B : PointedGroupoid.{u₃, v₃}} {i : PointedFunctor F E} {p : PointedFunctor E B}
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom)
    (heq : (cxfib i p η).IsEquivalence) : IsFibreSequence i p :=
  CategoryTheory.IsFibreSequence.ofEquivalence η hpt heq

/-- Basepoint isomorphism `(cxfib i p η).obj F.pt ≅ HomotopyFiber.pt p`. -/
abbrev cxfibObjPtIso {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
    {B : PointedGroupoid.{u₃, v₃}} (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom) :=
  CategoryTheory.cxfibObjPtIso i p η hpt

/-- Promote `cxfib i p η` to a pointed functor. -/
abbrev cxfibPointed {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
    {B : PointedGroupoid.{u₃, v₃}} (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom) :=
  CategoryTheory.cxfibPointed i p η hpt

/-- Fundamental group `π₁(X)` at the basepoint of a pointed groupoid `X`. -/
abbrev pi1 (X : PointedGroupoid.{u, v}) : Type v :=
  CategoryTheory.PointedGroupoid.pi1 X

/-- View an element of `pi1 X` as an endomorphism `X.pt ⟶ X.pt`. -/
abbrev pi1.toHom {X : PointedGroupoid.{u, v}} (γ : pi1 X) : X.pt ⟶ X.pt :=
  CategoryTheory.PointedGroupoid.pi1.toHom γ

/-- View an endomorphism `X.pt ⟶ X.pt` as an element of `pi1 X`. -/
abbrev pi1.ofHom {X : PointedGroupoid.{u, v}} (γ : X.pt ⟶ X.pt) : pi1 X :=
  CategoryTheory.PointedGroupoid.pi1.ofHom γ

/-- Extensionality for elements of `pi1 X`. -/
theorem pi1.ext {X : PointedGroupoid.{u, v}} {α β : pi1 X} (h : α.toHom = β.toHom) : α = β :=
  CategoryTheory.PointedGroupoid.pi1.ext h

/-- Promote a loop `β : pi1 X` to an automorphism `X.pt ≅ X.pt`. -/
abbrev pi1.toIso {X : PointedGroupoid.{u, v}} (β : pi1 X) : X.pt ≅ X.pt :=
  CategoryTheory.PointedGroupoid.pi1.toIso β

/-- Setoid of connected components in a pointed groupoid `X`. -/
abbrev pi0Setoid (X : PointedGroupoid.{u, v}) : Setoid X.carrier :=
  CategoryTheory.PointedGroupoid.pi0Setoid X

/-- Set of connected components `π₀(X)` of a pointed groupoid `X`. -/
abbrev pi0 (X : PointedGroupoid.{u, v}) : Type u :=
  CategoryTheory.PointedGroupoid.pi0 X

/-- Basepoint of `π₀(X)`. -/
abbrev pi0Pt (X : PointedGroupoid.{u, v}) : pi0 X :=
  CategoryTheory.PointedGroupoid.pi0Pt X

theorem pi0_mk_eq_mk_iff {X : PointedGroupoid.{u, v}} {x y : X.carrier} :
    Quotient.mk (pi0Setoid X) x = Quotient.mk (pi0Setoid X) y ↔ Nonempty (x ⟶ y) :=
  CategoryTheory.PointedGroupoid.pi0_mk_eq_mk_iff

/-- Group homomorphism `π₁(X) →* π₁(Y)` induced by a pointed functor. -/
abbrev pi1Map {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) : pi1 X →* pi1 Y :=
  CategoryTheory.PointedGroupoid.pi1Map f

theorem pi1Map_apply {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) (γ : pi1 X) :
    pi1Map f γ = f.mapPt.inv ≫ f.toFunctor.map γ ≫ f.mapPt.hom :=
  CategoryTheory.PointedGroupoid.pi1Map_apply f γ

theorem pi1Map_toHom {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) (γ : pi1 X) :
    pi1.toHom (pi1Map f γ) = f.mapPt.inv ≫ f.toFunctor.map (pi1.toHom γ) ≫ f.mapPt.hom :=
  CategoryTheory.PointedGroupoid.pi1Map_toHom f γ

/-- Pointed map `π₀(X) → π₀(Y)` induced by a pointed functor. -/
abbrev pi0Map {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) : pi0 X → pi0 Y :=
  CategoryTheory.PointedGroupoid.pi0Map f

theorem pi0Map_mk {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) (x : X.carrier) :
    pi0Map f (Quotient.mk (pi0Setoid X) x) = Quotient.mk (pi0Setoid Y) (f.toFunctor.obj x) :=
  CategoryTheory.PointedGroupoid.pi0Map_mk f x

theorem pi0Map_pt {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) : pi0Map f (pi0Pt X) = pi0Pt Y :=
  CategoryTheory.PointedGroupoid.pi0Map_pt f

/-- Convert a loop `β : pi1 B` to an object of `HomotopyFiber p.toFunctor B.pt` over `E.pt`. -/
abbrev fiberTwist {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    (p : PointedFunctor E B) (β : pi1 B) :=
  CategoryTheory.fiberTwist p β

/-- Deterministic connecting map `π₁(B) → π₀(F)`. -/
noncomputable abbrev connectingPi1Pi0Of
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B}
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (heq : (cxfib i p η).IsEquivalence) (β : pi1 B) : pi0 F :=
  CategoryTheory.connectingPi1Pi0Of η heq β

/-- Connecting map `π₁(B) → π₀(F)` associated to a fibre sequence `IsFibreSequence i p`. -/
noncomputable abbrev connectingPi1Pi0
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p) :
    pi1 B → pi0 F :=
  CategoryTheory.connectingPi1Pi0 hfib

/-- Exactness at `π₁(F)`: `pi1Map i` is injective for any fibre sequence. -/
theorem pi1Map_injective_of_fibreSequence
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p) :
    Function.Injective (pi1Map i) :=
  hfib.pi1Map_injective

/-- Exactness at `π₁(E)` in element form for a fibre sequence. -/
theorem pi1Map_eq_one_iff_exists
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p)
    (δ : pi1 E) :
    pi1Map p δ = 1 ↔ ∃ γ : pi1 F, pi1Map i γ = δ :=
  hfib.pi1Map_eq_one_iff_exists δ

/-- Exactness at `π₁(E)`: `(pi1Map i).range = (pi1Map p).ker`. -/
theorem range_pi1Map_eq_ker_pi1Map
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p) :
    (pi1Map i).range = (pi1Map p).ker :=
  hfib.range_pi1Map_eq_ker_pi1Map

/-- Exactness at `π₁(B)` for a fibre sequence. -/
theorem connectingPi1Pi0_fibreSequence_eq_pt_iff
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p)
    (β : pi1 B) :
    connectingPi1Pi0 hfib β = pi0Pt F ↔ ∃ δ : pi1 E, pi1Map p δ = β :=
  hfib.connectingPi1Pi0_eq_pt_iff β

/-- Exactness at `π₀(F)` for a fibre sequence. -/
theorem pi0Map_eq_pt_iff_mem_range_connectingPi1Pi0
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p)
    (x : pi0 F) :
    pi0Map i x = pi0Pt E ↔ ∃ β : pi1 B, connectingPi1Pi0 hfib β = x :=
  hfib.pi0Map_eq_pt_iff_mem_range_connecting x

/-- Exactness at `π₀(E)` for a fibre sequence. -/
theorem pi0Map_eq_pt_iff_mem_range_pi0Map
    {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    {i : PointedFunctor F E} {p : PointedFunctor E B} (hfib : IsFibreSequence i p)
    (y : pi0 E) :
    pi0Map p y = pi0Pt B ↔ ∃ x : pi0 F, pi0Map i x = y :=
  hfib.pi0Map_eq_pt_iff_mem_range_pi0Map y

end Papers.arxiv_2302_12678
