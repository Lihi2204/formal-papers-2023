module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.CategoryTheory.Category.Basic
public import Papers.arxiv_2308_00477.Syntax

/-!
# Partial Epistemic Frames, Models, and Hypergraph Morphisms

This module formalizes the definitions and categorical structures of Section 4.1 of Éric Goubault,
Roman Kniazev, and Jérémy Ledent, *A many-sorted epistemic logic for chromatic hypergraphs*
(`arXiv:2308.00477v1`), on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms:
1. **Partial epistemic frames (Section 4.1, Definition 22)**: `PartialEpistemicFrame` (a carrier
   `World` equipped with partial equivalence relations `rel a` such that every world is reflexive
   for at least one agent), alive worlds `AliveWorld`, the setoid `perSetoid`, equivalence classes
   `EquivClass`, `setRel`, frame morphisms `PartialEpistemicFrame.Hom`, and their `Category`
   instance.
2. **Morphisms of chromatic hypergraphs (Section 4.1, Definition 23)**:
   `ChromaticHypergraph.Hom` (`mapEdge`, `mapView`, `map_proj`), unique determination of `mapView`
   from `mapEdge` (`Hom.mapView_eq_of_mapEdge_eq`, `Hom.ext_mapEdge`), and the `Category`
   instance on `ChromaticHypergraph`.
3. **Partial epistemic models (Section 4.1)**: `PartialEpistemicModel` evaluated over the
   canonical multimodal syntax `MultiModal.Formula A ApE` via `MultiModal.Formula.KripkeSatisfies`
   (`PartialEpistemicModel.satisfies`), validity predicates (`ValidInModel`, `ValidOnFrame`,
   `ValidInAllModels`), morphisms `PartialEpistemicModel.Hom`, and their `Category` instance.
4. **Morphisms of chromatic hypergraph models (Section 4.1)**: `ChromaticHypergraphModel.Hom`
   preserving both agent and world valuations, and its `Category` instance.

## Main declarations
- `Papers.arxiv_2308_00477.PartialEpistemicFrame`, `PartialEpistemicFrame.AliveWorld`,
  `PartialEpistemicFrame.EquivClass`, `PartialEpistemicFrame.Hom`
- `Papers.arxiv_2308_00477.ChromaticHypergraph.Hom`
- `Papers.arxiv_2308_00477.PartialEpistemicModel`, `PartialEpistemicModel.satisfies`,
  `PartialEpistemicModel.ValidInModel`, `PartialEpistemicFrame.ValidOnFrame`,
  `PartialEpistemicModel.ValidInAllModels`, `PartialEpistemicModel.Hom`
- `Papers.arxiv_2308_00477.ChromaticHypergraphModel.Hom`

## Source correspondence
- `\label{sec:equivalence-frames}` (Section 4.1, Definition 22) ↔ `PartialEpistemicFrame`,
  `PartialEpistemicFrame.Hom`, `Category (PartialEpistemicFrame A)`
- Section 4.1, Definition 23 ↔ `ChromaticHypergraph.Hom`, `Category (ChromaticHypergraph A)`
- Section 4.1 ↔ `PartialEpistemicModel`,
  `PartialEpistemicModel.Hom`, `Category (PartialEpistemicModel A ApE)`,
  `ChromaticHypergraphModel.Hom`, `Category (ChromaticHypergraphModel A Ap ApE)`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_00477

open CategoryTheory

universe u v w₁ w₂

/-! ### Section 4.1: Partial Epistemic Frames (Definition 22) -/

/-- A partial epistemic frame over agent set `A` consists of a type `World` of worlds and a
family of partial equivalence relations `rel a` (symmetric and transitive) such that every world
is `rel a`-reflexive for at least one agent `a : A`. -/
structure PartialEpistemicFrame (A : Type u) : Type (max u (v + 1)) where
  /-- The carrier type of possible worlds. -/
  World : Type v
  /-- The partial indistinguishability relation $\sim_a$ for each agent `a : A`. -/
  rel : A → World → World → Prop
  /-- Symmetry of each relation $\sim_a$. -/
  rel_symm : ∀ (a : A) {w w' : World}, rel a w w' → rel a w' w
  /-- Transitivity of each relation $\sim_a$. -/
  rel_trans : ∀ (a : A) {w₁ w₂ w₃ : World}, rel a w₁ w₂ → rel a w₂ w₃ → rel a w₁ w₃
  /-- Non-emptiness: every world has at least one alive agent (`rel a w w`). -/
  exists_rel_self : ∀ w : World, ∃ a : A, rel a w w

namespace PartialEpistemicFrame

variable {A : Type u}

/-- If `w ~_a w'`, then `w` is reflexive for `a` (`w ~_a w`). -/
theorem rel_self_left (M : PartialEpistemicFrame.{u, v} A) {a : A} {w w' : M.World}
    (h : M.rel a w w') : M.rel a w w :=
  M.rel_trans a h (M.rel_symm a h)

/-- If `w ~_a w'`, then `w'` is reflexive for `a` (`w' ~_a w'`). -/
theorem rel_self_right (M : PartialEpistemicFrame.{u, v} A) {a : A} {w w' : M.World}
    (h : M.rel a w w') : M.rel a w' w' :=
  M.rel_trans a (M.rel_symm a h) h

/-- Symmetry equivalence `M.rel a w w' ↔ M.rel a w' w` for partial epistemic frames. -/
theorem rel_comm (M : PartialEpistemicFrame.{u, v} A) (a : A) (w w' : M.World) :
    M.rel a w w' ↔ M.rel a w' w :=
  ⟨M.rel_symm a, M.rel_symm a⟩

/-- The subtype of worlds in which agent `a` is alive (`M.rel a w w`). -/
abbrev AliveWorld (M : PartialEpistemicFrame.{u, v} A) (a : A) : Type v :=
  {w : M.World // M.rel a w w}

/-- The setoid on `M.AliveWorld a` induced by the partial equivalence relation `M.rel a`. -/
@[expose] def perSetoid (M : PartialEpistemicFrame.{u, v} A) (a : A) :
    Setoid (M.AliveWorld a) where
  r w₁ w₂ := M.rel a w₁.1 w₂.1
  iseqv := ⟨fun w => w.2, fun h => M.rel_symm a h, fun h₁ h₂ => M.rel_trans a h₁ h₂⟩

@[simp, grind =] theorem perSetoid_rel (M : PartialEpistemicFrame.{u, v} A) (a : A)
    (w₁ w₂ : M.AliveWorld a) : (M.perSetoid a).r w₁ w₂ ↔ M.rel a w₁.1 w₂.1 :=
  Iff.rfl

/-- The type of equivalence classes $M / {\sim_a}$ of `a`-alive worlds. -/
abbrev EquivClass (M : PartialEpistemicFrame.{u, v} A) (a : A) : Type v :=
  Quotient (M.perSetoid a)

/-- The equivalence class $[w]_a \in M / {\sim_a}$ of a world `w` in which `a` is alive. -/
@[expose] def mkEquivClass (M : PartialEpistemicFrame.{u, v} A) (a : A) (w : M.World)
    (hw : M.rel a w w) : M.EquivClass a :=
  Quotient.mk (M.perSetoid a) ⟨w, hw⟩

@[simp, grind =] theorem mkEquivClass_eq_iff (M : PartialEpistemicFrame.{u, v} A) (a : A)
    {w₁ w₂ : M.World} (hw₁ : M.rel a w₁ w₁) (hw₂ : M.rel a w₂ w₂) :
    M.mkEquivClass a w₁ hw₁ = M.mkEquivClass a w₂ hw₂ ↔ M.rel a w₁ w₂ :=
  Quotient.eq (r := M.perSetoid a)

/-- Accessibility relation of a partial epistemic frame packaged as a `SetRel`. -/
@[expose] def setRel (M : PartialEpistemicFrame.{u, v} A) (a : A) :
    SetRel M.World M.World :=
  {p | M.rel a p.1 p.2}

lemma setRel_def (M : PartialEpistemicFrame.{u, v} A) (a : A) :
    M.setRel a = {p | M.rel a p.1 p.2} :=
  setRel.eq_def M a

@[simp, grind =] theorem mem_setRel_iff (M : PartialEpistemicFrame.{u, v} A) (a : A)
    (w w' : M.World) : (w, w') ∈ M.setRel a ↔ M.rel a w w' :=
  Iff.rfl

/-- A morphism of partial epistemic frames $f : M \to M'$ is a function on worlds preserving
every agent's partial equivalence relation $\sim_a$. -/
structure Hom (M M' : PartialEpistemicFrame.{u, v} A) : Type v where
  /-- The underlying map on worlds. -/
  toFun : M.World → M'.World
  /-- Preservation of each agent's partial equivalence relation. -/
  map_rel : ∀ (a : A) {w w' : M.World}, M.rel a w w' → M'.rel a (toFun w) (toFun w')

namespace Hom

/-- Extensionality for morphisms of partial epistemic frames on underlying world maps. -/
@[ext] theorem ext_toFun {M M' : PartialEpistemicFrame.{u, v} A} {f g : Hom M M'}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- The identity morphism on a partial epistemic frame. -/
@[expose] def id (M : PartialEpistemicFrame.{u, v} A) : Hom M M where
  toFun := _root_.id
  map_rel := fun _ {_ _} h => h

/-- Composition of morphisms of partial epistemic frames. -/
@[expose] def comp {M₁ M₂ M₃ : PartialEpistemicFrame.{u, v} A} (f : Hom M₁ M₂) (g : Hom M₂ M₃) :
    Hom M₁ M₃ where
  toFun := g.toFun ∘ f.toFun
  map_rel := fun a {_ _} h => g.map_rel a (f.map_rel a h)

/-- Induced map on `a`-alive worlds along a morphism of partial epistemic frames. -/
def mapAliveWorld {M M' : PartialEpistemicFrame.{u, v} A} (f : Hom M M') (a : A)
    (w : M.AliveWorld a) : M'.AliveWorld a :=
  ⟨f.toFun w.1, f.map_rel a w.2⟩

lemma mapAliveWorld_def {M M' : PartialEpistemicFrame.{u, v} A} (f : Hom M M') (a : A)
    (w : M.AliveWorld a) : f.mapAliveWorld a w = ⟨f.toFun w.1, f.map_rel a w.2⟩ := by
  rw [mapAliveWorld.eq_def]

@[simp, grind =] theorem id_toFun (M : PartialEpistemicFrame.{u, v} A) :
    (Hom.id M).toFun = _root_.id := by
  rw [Hom.id.eq_def]

@[simp, grind =] theorem comp_toFun {M₁ M₂ M₃ : PartialEpistemicFrame.{u, v} A}
    (f : Hom M₁ M₂) (g : Hom M₂ M₃) : (Hom.comp f g).toFun = g.toFun ∘ f.toFun := by
  rw [Hom.comp.eq_def]

@[simp, grind =] theorem mapAliveWorld_coe {M M' : PartialEpistemicFrame.{u, v} A}
    (f : Hom M M') (a : A) (w : M.AliveWorld a) :
    (f.mapAliveWorld a w : M'.World) = f.toFun w.1 := by
  rw [mapAliveWorld.eq_def]

/-- Induced map on `a`-equivalence classes along a morphism of partial epistemic frames. -/
def mapEquivClass {M M' : PartialEpistemicFrame.{u, v} A} (f : Hom M M') (a : A) :
    M.EquivClass a → M'.EquivClass a :=
  Quotient.map (f.mapAliveWorld a) fun x y h => by
    change M'.rel a (f.mapAliveWorld a x).1 (f.mapAliveWorld a y).1
    rw [mapAliveWorld_coe, mapAliveWorld_coe]
    exact f.map_rel a h

lemma mapEquivClass_def {M M' : PartialEpistemicFrame.{u, v} A} (f : Hom M M') (a : A) :
    f.mapEquivClass a = Quotient.map (f.mapAliveWorld a) fun x y h => by
      change M'.rel a (f.mapAliveWorld a x).1 (f.mapAliveWorld a y).1
      rw [mapAliveWorld_coe, mapAliveWorld_coe]
      exact f.map_rel a h := by
  rw [mapEquivClass.eq_def]

@[simp, grind =] theorem mapEquivClass_mk {M M' : PartialEpistemicFrame.{u, v} A}
    (f : Hom M M') (a : A) {w : M.World} (hw : M.rel a w w) :
    f.mapEquivClass a (M.mkEquivClass a w hw) =
      M'.mkEquivClass a (f.toFun w) (f.map_rel a hw) := by
  rw [mapEquivClass.eq_def, mkEquivClass, Quotient.map_mk, mkEquivClass]
  apply Quotient.sound
  change M'.rel a (f.mapAliveWorld a ⟨w, hw⟩).1 (f.toFun w)
  rw [mapAliveWorld_coe]
  exact f.map_rel a hw

end Hom

/-- Category structure on partial epistemic frames over agent set `A`. -/
instance instCategory : Category.{v} (PartialEpistemicFrame.{u, v} A) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext_toFun (by rw [Hom.comp_toFun, Hom.id_toFun]; rfl)
  comp_id _ := Hom.ext_toFun (by rw [Hom.comp_toFun, Hom.id_toFun]; rfl)
  assoc _ _ _ := Hom.ext_toFun (by simp only [Hom.comp_toFun]; rfl)

/-- Extensionality for morphisms in the category of partial epistemic frames. -/
@[ext] theorem hom_ext {M M' : PartialEpistemicFrame.{u, v} A} {f g : M ⟶ M'}
    (h : f.toFun = g.toFun) : f = g :=
  Hom.ext_toFun h

@[simp, grind =] theorem id_toFun (M : PartialEpistemicFrame.{u, v} A) :
    (𝟙 M : M ⟶ M).toFun = _root_.id :=
  Hom.id_toFun M

@[simp, grind =] theorem comp_toFun {M₁ M₂ M₃ : PartialEpistemicFrame.{u, v} A}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  Hom.comp_toFun f g

end PartialEpistemicFrame

/-! ### Section 4.1: Chromatic Hypergraph Morphisms (Definition 23) -/

namespace ChromaticHypergraph

variable {A : Type u}

/-- A morphism of chromatic hypergraphs $f : H \to H'$ consists of a map on hyperedges
`mapEdge : H.Edge → H'.Edge` and a family of maps on agent views
`mapView a : H.View a → H'.View a` commuting with the partial projections $\mathrm{pr}_a$. -/
structure Hom (H H' : ChromaticHypergraph.{u, v} A) : Type (max u v) where
  /-- The underlying map on hyperedges (worlds). -/
  mapEdge : H.Edge → H'.Edge
  /-- The family of maps on views of each agent `a : A`. -/
  mapView : ∀ a : A, H.View a → H'.View a
  /-- Compatibility with partial projections: if `H.proj a e = some v`, then
  `H'.proj a (mapEdge e) = some (mapView a v)`. -/
  map_proj : ∀ (a : A) {e : H.Edge} {v : H.View a},
    H.proj a e = some v → H'.proj a (mapEdge e) = some (mapView a v)

namespace Hom

/-- In any chromatic hypergraph morphism, `mapView` is uniquely determined by `mapEdge` because
each partial projection `proj a` is surjective. -/
theorem mapView_eq_of_mapEdge_eq {H H' : ChromaticHypergraph.{u, v} A} {f g : Hom H H'}
    (h : f.mapEdge = g.mapEdge) : f.mapView = g.mapView := by
  funext a v
  rcases H.proj_surj a v with ⟨e, he⟩
  have hf := f.map_proj a he
  have hg := g.map_proj a he
  rw [h] at hf
  exact Option.some.inj (hf.symm.trans hg)

/-- Extensionality for chromatic hypergraph morphisms via their edge maps alone. -/
@[ext] theorem ext_mapEdge {H H' : ChromaticHypergraph.{u, v} A} {f g : Hom H H'}
    (h : f.mapEdge = g.mapEdge) : f = g := by
  have hv : f.mapView = g.mapView := mapView_eq_of_mapEdge_eq h
  cases f
  cases g
  simp only at h hv
  subst h
  subst hv
  rfl

/-- The identity morphism on a chromatic hypergraph. -/
@[expose] def id (H : ChromaticHypergraph.{u, v} A) : Hom H H where
  mapEdge := _root_.id
  mapView _ := _root_.id
  map_proj := fun _ {_ _} h => h

/-- Composition of chromatic hypergraph morphisms. -/
@[expose] def comp {H₁ H₂ H₃ : ChromaticHypergraph.{u, v} A} (f : Hom H₁ H₂) (g : Hom H₂ H₃) :
    Hom H₁ H₃ where
  mapEdge := g.mapEdge ∘ f.mapEdge
  mapView a := g.mapView a ∘ f.mapView a
  map_proj := fun a {_ _} h => g.map_proj a (f.map_proj a h)

@[simp, grind =] theorem id_mapEdge (H : ChromaticHypergraph.{u, v} A) :
    (Hom.id H).mapEdge = _root_.id := by
  rw [Hom.id.eq_def]

@[simp, grind =] theorem id_mapView (H : ChromaticHypergraph.{u, v} A) (a : A) :
    (Hom.id H).mapView a = _root_.id := by
  rw [Hom.id.eq_def]

@[simp, grind =] theorem comp_mapEdge {H₁ H₂ H₃ : ChromaticHypergraph.{u, v} A}
    (f : Hom H₁ H₂) (g : Hom H₂ H₃) : (Hom.comp f g).mapEdge = g.mapEdge ∘ f.mapEdge := by
  rw [Hom.comp.eq_def]

@[simp, grind =] theorem comp_mapView {H₁ H₂ H₃ : ChromaticHypergraph.{u, v} A}
    (f : Hom H₁ H₂) (g : Hom H₂ H₃) (a : A) :
    (Hom.comp f g).mapView a = g.mapView a ∘ f.mapView a := by
  rw [Hom.comp.eq_def]

end Hom

/-- Category structure on chromatic hypergraphs over agent set `A`. -/
instance instCategory : Category.{max u v} (ChromaticHypergraph.{u, v} A) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext_mapEdge (by rw [Hom.comp_mapEdge, Hom.id_mapEdge]; rfl)
  comp_id _ := Hom.ext_mapEdge (by rw [Hom.comp_mapEdge, Hom.id_mapEdge]; rfl)
  assoc _ _ _ := Hom.ext_mapEdge (by simp only [Hom.comp_mapEdge]; rfl)

/-- Extensionality for morphisms in the category of chromatic hypergraphs. -/
@[ext] theorem hom_ext {H H' : ChromaticHypergraph.{u, v} A} {f g : H ⟶ H'}
    (h : f.mapEdge = g.mapEdge) : f = g :=
  Hom.ext_mapEdge h

@[simp, grind =] theorem id_mapEdge (H : ChromaticHypergraph.{u, v} A) :
    (𝟙 H : H ⟶ H).mapEdge = _root_.id :=
  Hom.id_mapEdge H

@[simp, grind =] theorem id_mapView (H : ChromaticHypergraph.{u, v} A) (a : A) :
    (𝟙 H : H ⟶ H).mapView a = _root_.id :=
  Hom.id_mapView H a

@[simp, grind =] theorem comp_mapEdge {H₁ H₂ H₃ : ChromaticHypergraph.{u, v} A}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) : (f ≫ g).mapEdge = g.mapEdge ∘ f.mapEdge :=
  Hom.comp_mapEdge f g

@[simp, grind =] theorem comp_mapView {H₁ H₂ H₃ : ChromaticHypergraph.{u, v} A}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (a : A) : (f ≫ g).mapView a = g.mapView a ∘ f.mapView a :=
  Hom.comp_mapView f g a

end ChromaticHypergraph

/-! ### Section 4.1: Partial Epistemic Models -/

/-- A partial epistemic model extends a partial epistemic frame with an atomic valuation
`valWorld : ApE → Set World` assigning truth sets to propositional atoms. -/
structure PartialEpistemicModel (A : Type u) (ApE : Type w₂) :
    Type (max u (v + 1) w₂) extends PartialEpistemicFrame.{u, v} A where
  /-- Atomic valuation assigning to each proposition `p : ApE` a set of worlds. -/
  valWorld : ApE → Set World

namespace PartialEpistemicModel

variable {A : Type u} {ApE : Type w₂}

/-- Accessibility relation of a partial epistemic model packaged as a `SetRel`. -/
@[expose] def setRel (M : PartialEpistemicModel.{u, v, w₂} A ApE) (a : A) :
    SetRel M.World M.World :=
  M.toPartialEpistemicFrame.setRel a

lemma setRel_def (M : PartialEpistemicModel.{u, v, w₂} A ApE) (a : A) :
    M.setRel a = M.toPartialEpistemicFrame.setRel a :=
  setRel.eq_def M a

@[simp, grind =] theorem mem_setRel_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (a : A) (w w' : M.World) : (w, w') ∈ M.setRel a ↔ M.rel a w w' :=
  Iff.rfl

/-- Satisfaction $M, w \models \varphi$ of a multimodal epistemic formula in a partial epistemic
model, delegated to `MultiModal.Formula.KripkeSatisfies`. -/
def satisfies (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World)
    (φ : MultiModal.Formula A ApE) : Prop :=
  φ.KripkeSatisfies M.setRel M.valWorld w

lemma satisfies_def (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World)
    (φ : MultiModal.Formula A ApE) :
    M.satisfies w φ = φ.KripkeSatisfies M.setRel M.valWorld w :=
  satisfies.eq_def M w φ

@[simp, grind =] theorem satisfies_var_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (p : ApE) : M.satisfies w (.var p) ↔ w ∈ M.valWorld p :=
  MultiModal.Formula.kripkeSatisfies_var

@[simp, grind =] theorem satisfies_bot_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) : M.satisfies w .bot ↔ False :=
  MultiModal.Formula.kripkeSatisfies_bot

@[simp, grind =] theorem satisfies_neg_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (φ : MultiModal.Formula A ApE) :
    M.satisfies w (.neg φ) ↔ ¬ M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_neg

@[simp, grind =] theorem satisfies_and_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (φ ψ : MultiModal.Formula A ApE) :
    M.satisfies w (.and φ ψ) ↔ M.satisfies w φ ∧ M.satisfies w ψ :=
  MultiModal.Formula.kripkeSatisfies_and

@[simp, grind =] theorem satisfies_box_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (a : A) (φ : MultiModal.Formula A ApE) :
    M.satisfies w (.box a φ) ↔ ∀ w' : M.World, M.rel a w w' → M.satisfies w' φ :=
  MultiModal.Formula.kripkeSatisfies_box

@[simp, grind =] theorem satisfies_top_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) : M.satisfies w .top ↔ True :=
  MultiModal.Formula.kripkeSatisfies_top

@[simp, grind =] theorem satisfies_or_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (φ ψ : MultiModal.Formula A ApE) :
    M.satisfies w (.or φ ψ) ↔ M.satisfies w φ ∨ M.satisfies w ψ :=
  MultiModal.Formula.kripkeSatisfies_or

@[simp, grind =] theorem satisfies_imp_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (φ ψ : MultiModal.Formula A ApE) :
    M.satisfies w (.imp φ ψ) ↔ (M.satisfies w φ → M.satisfies w ψ) :=
  MultiModal.Formula.kripkeSatisfies_imp

@[simp, grind =] theorem satisfies_iff_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (φ ψ : MultiModal.Formula A ApE) :
    M.satisfies w (.iff φ ψ) ↔ (M.satisfies w φ ↔ M.satisfies w ψ) :=
  MultiModal.Formula.kripkeSatisfies_iff

@[simp, grind =] theorem satisfies_dia_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (a : A) (φ : MultiModal.Formula A ApE) :
    M.satisfies w (.dia a φ) ↔ ∃ w' : M.World, M.rel a w w' ∧ M.satisfies w' φ :=
  MultiModal.Formula.kripkeSatisfies_dia

@[simp, grind =] theorem satisfies_conjList_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (l : List (MultiModal.Formula A ApE)) :
    M.satisfies w (.conjList l) ↔ ∀ φ ∈ l, M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_conjList

@[simp, grind =] theorem satisfies_disjList_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (w : M.World) (l : List (MultiModal.Formula A ApE)) :
    M.satisfies w (.disjList l) ↔ ∃ φ ∈ l, M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_disjList

/-- Every classical propositional tautology holds at every world of every partial epistemic
model. -/
theorem satisfies_of_isPropositionalTautology (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    {w : M.World} {φ : MultiModal.Formula A ApE} (h : φ.IsPropositionalTautology) :
    M.satisfies w φ :=
  (MultiModal.isNormalLogic_kripkeFrameLogic M.setRel).taut φ h M.valWorld w

/-- Validity of a multimodal formula in a single partial epistemic model `M`. -/
def ValidInModel (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (φ : MultiModal.Formula A ApE) : Prop :=
  φ.KripkeValidInModel M.setRel M.valWorld

lemma validInModel_def (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (φ : MultiModal.Formula A ApE) :
    M.ValidInModel φ = φ.KripkeValidInModel M.setRel M.valWorld :=
  ValidInModel.eq_def M φ

@[simp, grind =] theorem validInModel_iff (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (φ : MultiModal.Formula A ApE) :
    M.ValidInModel φ ↔ ∀ w : M.World, M.satisfies w φ :=
  Iff.rfl

/-- Global validity of a multimodal formula across all partial epistemic models. -/
def ValidInAllModels (φ : MultiModal.Formula A ApE) : Prop :=
  ∀ M : PartialEpistemicModel.{u, v, w₂} A ApE, M.ValidInModel φ

lemma validInAllModels_def (φ : MultiModal.Formula A ApE) :
    ValidInAllModels.{u, v, w₂} φ =
      ∀ M : PartialEpistemicModel.{u, v, w₂} A ApE, M.ValidInModel φ :=
  ValidInAllModels.eq_def φ

@[simp, grind =] theorem validInAllModels_iff (φ : MultiModal.Formula A ApE) :
    ValidInAllModels.{u, v, w₂} φ ↔
      ∀ (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World), M.satisfies w φ :=
  Iff.rfl

end PartialEpistemicModel

namespace PartialEpistemicFrame

/-- Frame validity of a multimodal formula on a partial epistemic frame `F` across all atomic
valuations on `F.World`. -/
def ValidOnFrame {A : Type u} (F : PartialEpistemicFrame.{u, v} A) {ApE : Type w₂}
    (φ : MultiModal.Formula A ApE) : Prop :=
  φ.KripkeValidOnFrame F.setRel

lemma validOnFrame_def {A : Type u} (F : PartialEpistemicFrame.{u, v} A) {ApE : Type w₂}
    (φ : MultiModal.Formula A ApE) :
    F.ValidOnFrame φ = φ.KripkeValidOnFrame F.setRel :=
  ValidOnFrame.eq_def F φ

@[simp, grind =] theorem validOnFrame_iff {A : Type u} (F : PartialEpistemicFrame.{u, v} A)
    {ApE : Type w₂} (φ : MultiModal.Formula A ApE) :
    F.ValidOnFrame φ ↔
      ∀ (val : ApE → Set F.World) (w : F.World),
        (PartialEpistemicModel.mk F val).satisfies w φ :=
  Iff.rfl

end PartialEpistemicFrame

namespace PartialEpistemicModel

variable {A : Type u} {ApE : Type w₂}

/-- A morphism of partial epistemic models $f : M \to M'$ is a morphism of underlying partial
epistemic frames preserving world atomic valuations. -/
structure Hom (M M' : PartialEpistemicModel.{u, v, w₂} A ApE) : Type v extends
    PartialEpistemicFrame.Hom M.toPartialEpistemicFrame M'.toPartialEpistemicFrame where
  /-- Preservation of world atomic valuations. -/
  map_valWorld : ∀ (p : ApE) {w : M.World}, w ∈ M.valWorld p → toFun w ∈ M'.valWorld p

namespace Hom

/-- Extensionality for morphisms of partial epistemic models via their underlying world maps. -/
@[ext] theorem ext_toFun {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} {f g : Hom M M'}
    (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk fFrame _ =>
    cases g with
    | mk gFrame _ =>
      have hf : fFrame = gFrame := PartialEpistemicFrame.Hom.ext_toFun h
      subst hf
      rfl

/-- The identity morphism on a partial epistemic model. -/
@[expose] def id (M : PartialEpistemicModel.{u, v, w₂} A ApE) : Hom M M where
  toFun := _root_.id
  map_rel := fun _ {_ _} h => h
  map_valWorld := fun _ {_} h => h

/-- Composition of morphisms of partial epistemic models. -/
@[expose] def comp {M₁ M₂ M₃ : PartialEpistemicModel.{u, v, w₂} A ApE}
    (f : Hom M₁ M₂) (g : Hom M₂ M₃) : Hom M₁ M₃ where
  toFun := g.toFun ∘ f.toFun
  map_rel := fun a {_ _} h => g.map_rel a (f.map_rel a h)
  map_valWorld := fun p {_} h => g.map_valWorld p (f.map_valWorld p h)

@[simp, grind =] theorem id_toFun (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (Hom.id M).toFun = _root_.id := by
  rw [Hom.id.eq_def]

@[simp, grind =] theorem comp_toFun {M₁ M₂ M₃ : PartialEpistemicModel.{u, v, w₂} A ApE}
    (f : Hom M₁ M₂) (g : Hom M₂ M₃) : (Hom.comp f g).toFun = g.toFun ∘ f.toFun := by
  rw [Hom.comp.eq_def]

end Hom

/-- Category structure on partial epistemic models over `A` and `ApE`. -/
instance instCategory : Category.{v} (PartialEpistemicModel.{u, v, w₂} A ApE) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext_toFun (by rw [Hom.comp_toFun, Hom.id_toFun]; rfl)
  comp_id _ := Hom.ext_toFun (by rw [Hom.comp_toFun, Hom.id_toFun]; rfl)
  assoc _ _ _ := Hom.ext_toFun (by simp only [Hom.comp_toFun]; rfl)

@[simp, grind =] theorem id_toFun (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (𝟙 M : M ⟶ M).toFun = _root_.id :=
  Hom.id_toFun M

@[simp, grind =] theorem comp_toFun {M₁ M₂ M₃ : PartialEpistemicModel.{u, v, w₂} A ApE}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  Hom.comp_toFun f g

/-- Extensionality for morphisms in the category of partial epistemic models. -/
@[ext] theorem hom_ext {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} {f g : M ⟶ M'}
    (h : f.toFun = g.toFun) : f = g :=
  Hom.ext_toFun h

end PartialEpistemicModel

/-! ### Section 4.1: Chromatic Hypergraph Model Morphisms -/

namespace ChromaticHypergraphModel

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- A morphism of chromatic hypergraph models $f : M \to M'$ is a morphism of underlying
chromatic hypergraphs preserving both agent and world atomic valuations. -/
structure Hom (M M' : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    Type (max u v) extends
    ChromaticHypergraph.Hom M.toChromaticHypergraph M'.toChromaticHypergraph where
  /-- Preservation of agent atomic valuations. -/
  map_valAgent : ∀ (a : A) (p : Ap a) {v : M.View a},
    v ∈ M.valAgent a p → mapView a v ∈ M'.valAgent a p
  /-- Preservation of world atomic valuations. -/
  map_valWorld : ∀ (p : ApE) {e : M.Edge},
    e ∈ M.valWorld p → mapEdge e ∈ M'.valWorld p

namespace Hom

/-- Extensionality for morphisms of chromatic hypergraph models via their edge maps alone. -/
@[ext] theorem ext_mapEdge {M M' : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE}
    {f g : Hom M M'} (h : f.mapEdge = g.mapEdge) : f = g := by
  cases f with
  | mk fGraph _ _ =>
    cases g with
    | mk gGraph _ _ =>
      have hg : fGraph = gGraph := ChromaticHypergraph.Hom.ext_mapEdge h
      subst hg
      rfl

/-- The identity morphism on a chromatic hypergraph model. -/
@[expose] def id (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) : Hom M M where
  mapEdge := _root_.id
  mapView _ := _root_.id
  map_proj := fun _ {_ _} h => h
  map_valAgent := fun _ _ {_} h => h
  map_valWorld := fun _ {_} h => h

/-- Composition of morphisms of chromatic hypergraph models. -/
@[expose] def comp {M₁ M₂ M₃ : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE}
    (f : Hom M₁ M₂) (g : Hom M₂ M₃) : Hom M₁ M₃ where
  mapEdge := g.mapEdge ∘ f.mapEdge
  mapView a := g.mapView a ∘ f.mapView a
  map_proj := fun a {_ _} h => g.map_proj a (f.map_proj a h)
  map_valAgent := fun a p {_} h => g.map_valAgent a p (f.map_valAgent a p h)
  map_valWorld := fun p {_} h => g.map_valWorld p (f.map_valWorld p h)

@[simp, grind =] theorem id_mapEdge (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (Hom.id M).mapEdge = _root_.id := by
  rw [Hom.id.eq_def]

@[simp, grind =] theorem comp_mapEdge
    {M₁ M₂ M₃ : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE}
    (f : Hom M₁ M₂) (g : Hom M₂ M₃) : (Hom.comp f g).mapEdge = g.mapEdge ∘ f.mapEdge := by
  rw [Hom.comp.eq_def]

end Hom

/-- Category structure on chromatic hypergraph models over `A`, `Ap`, and `ApE`. -/
instance instCategory :
    Category.{max u v} (ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext_mapEdge (by rw [Hom.comp_mapEdge, Hom.id_mapEdge]; rfl)
  comp_id _ := Hom.ext_mapEdge (by rw [Hom.comp_mapEdge, Hom.id_mapEdge]; rfl)
  assoc _ _ _ := Hom.ext_mapEdge (by simp only [Hom.comp_mapEdge]; rfl)

@[simp, grind =] theorem id_mapEdge (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (𝟙 M : M ⟶ M).mapEdge = _root_.id :=
  Hom.id_mapEdge M

@[simp, grind =] theorem comp_mapEdge
    {M₁ M₂ M₃ : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : (f ≫ g).mapEdge = g.mapEdge ∘ f.mapEdge :=
  Hom.comp_mapEdge f g

/-- Extensionality for morphisms in the category of chromatic hypergraph models. -/
@[ext] theorem hom_ext {M M' : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE}
    {f g : M ⟶ M'} (h : f.mapEdge = g.mapEdge) : f = g :=
  Hom.ext_mapEdge h

end ChromaticHypergraphModel

end Papers.arxiv_2308_00477
