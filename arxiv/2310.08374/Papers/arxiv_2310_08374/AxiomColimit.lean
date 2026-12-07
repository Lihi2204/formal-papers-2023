module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08374.RichIndexing
public import Papers.arxiv_2310_08374.AddAxiom
public import Papers.arxiv_2310_08374.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The Henkin Axiom Colimit `richCompletion P` (`P⃗`) and Richness (Theorem 3.11)

This module formalizes the second directed-colimit construction of Section 3.2 (the directed
diagram `Δ : I ⥤ Doctrine`, its colimit `P⃗`, and Remark `rmk:recap`) together with Theorem 3.11
of Section 3.3 (richness of `P⃗`) from Francesca Guffanti, "Rich doctrines and Henkin's Theorem"
(`arXiv:2310.08374v2`).

Given an implicational existential doctrine `P : Doctrine.{u, v, w}`, let
`P̲ := constColimit P (RichIdx P)` and let `I := Finset (P.C × RichIdx P)` ordered by inclusion.
For each finite set `U ∈ I`, we form the finite conjunction `henkinAxiomFinset P U` of the closed
Henkin witness axioms `henkinAxiom P B j` for `(B, j) ∈ U`, and construct the diagram
`axiomDiagram P : I ⥤ Doctrine` sending `U` to `addAxiom P̲ (henkinAxiomFinset P U)`.

## Main declarations

- `henkinAxiomFinset` and API lemmas (`henkinAxiomFinset_empty`, `henkinAxiomFinset_singleton`,
  `henkinAxiomFinset_insert`, `henkinAxiomFinset_le_of_mem`, `henkinAxiomFinset_anti`,
  `le_henkinAxiomFinset_iff`).
- `axiomDiagramObj`, `axiomDiagramMap`, `axiomDiagram`: the directed diagram `Δ : I ⥤ Doctrine`
  together with all 10 inherited logical structures and transition preservation theorems.
- `richCompletion`, `axiomColimitHom`, `richCompletionHom`: the colimit doctrine `P⃗` and the
  canonical doctrine morphisms `P̲ → P⃗` and `P → P⃗` (Remark `rmk:recap`), together with all 10
  inherited logical structures and morphism preservation theorems.
- Base-category and fiber characterizations: `axiomColimitHom_base_obj_surjective`,
  `axiomColimitHom_base_obj_injective`, `richCompletionHom_base_obj_surjective`,
  `richCompletionHom_base_obj_injective`, `axiomColimitObjEquiv`, `richCompletionObjEquiv`,
  `axiomColimitHom_base_map_injective`, `axiomColimitHom_base_map_surjective`,
  `axiomColimitHom_base_fullyFaithful`, `axiomColimitHom_base_isEquivalence`,
  `axiomColimitHom_app_surjective`, `axiomColimitHom_app_le_iff`,
  `richCompletion_top_le_bot_iff`, and `axiomColimitHom_henkinAxiom_eq_top`.
- Universal property out of `constColimit P (RichIdx P)`: `axiomColimitDesc`,
  `axiomColimitHom_comp_desc`, `axiomColimitDesc_unique`, and preservation of all 10 logical
  structures.
- `richCompletion_isRich`: Theorem 3.11, proving `IsRich (richCompletion P)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

/-! ### Private helpers -/

section PrivateHelpers

private lemma reindex_terminal_from_self (D : Doctrine.{u, v, w}) (φ : D.fiber (⊤_ D.C)) :
    D.reindex (terminal.from (⊤_ D.C)) φ = φ := by
  have h : terminal.from (⊤_ D.C) = 𝟙 (⊤_ D.C) := terminal.hom_ext _ _
  rw [h, D.reindex_id]

private lemma reindex_iso_le_iff_local {D : Doctrine.{u, v, w}} {X Y : D.C} (e : X ≅ Y)
    (α β : D.fiber Y) :
    D.reindex e.hom α ≤ D.reindex e.hom β ↔ α ≤ β := by
  constructor
  · intro h
    have h' := D.reindex_mono e.inv h
    simpa using h'
  · exact fun h ↦ D.reindex_mono e.hom h

end PrivateHelpers

/-! ### 1. Finite conjunction of Henkin axioms -/

section HenkinAxiomFinset

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

/-- Finite conjunction `⋀_{(B, j) ∈ U} henkinAxiom P B j` in the terminal fiber of
`constColimit P (RichIdx P)`. -/
def henkinAxiomFinset (U : Finset (P.C × RichIdx P)) :
    (constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C) :=
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  U.inf (fun p ↦ henkinAxiom P p.1 p.2)

/-- The empty conjunction of Henkin axioms is the top element of `P̲(⊤)`. -/
@[simp] theorem henkinAxiomFinset_empty :
    henkinAxiomFinset P ∅ =
      (constColimit P (RichIdx P)).top (⊤_ (constColimit P (RichIdx P)).C) := by
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  exact Finset.inf_empty

/-- The singleton conjunction `henkinAxiomFinset P {(B, j)}` is `henkinAxiom P B j`. -/
@[simp] theorem henkinAxiomFinset_singleton (B : P.C) (j : RichIdx P) :
    henkinAxiomFinset P {(B, j)} = henkinAxiom P B j := by
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  exact Finset.inf_singleton

/-- Inserting a pair `(B, j)` takes the binary meet with `henkinAxiom P B j`. -/
@[simp] theorem henkinAxiomFinset_insert [DecidableEq (P.C × RichIdx P)]
    (p : P.C × RichIdx P) (U : Finset (P.C × RichIdx P)) :
    henkinAxiomFinset P (insert p U) =
      (constColimit P (RichIdx P)).inf (⊤_ (constColimit P (RichIdx P)).C)
        (henkinAxiom P p.1 p.2) (henkinAxiomFinset P U) := by
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  exact Finset.inf_insert

/-- Every Henkin axiom indexed in `U` lies above `henkinAxiomFinset P U`. -/
theorem henkinAxiomFinset_le_of_mem {U : Finset (P.C × RichIdx P)} {B : P.C} {j : RichIdx P}
    (h : (B, j) ∈ U) :
    henkinAxiomFinset P U ≤ henkinAxiom P B j := by
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  exact Finset.inf_le (f := fun p : P.C × RichIdx P ↦ henkinAxiom P p.1 p.2) h

/-- `henkinAxiomFinset P` is antitone with respect to finset inclusion. -/
theorem henkinAxiomFinset_anti {U V : Finset (P.C × RichIdx P)} (h : U ⊆ V) :
    henkinAxiomFinset P V ≤ henkinAxiomFinset P U := by
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  exact Finset.inf_mono h

/-- Lower-bound characterization of `henkinAxiomFinset P U`. -/
theorem le_henkinAxiomFinset_iff {U : Finset (P.C × RichIdx P)}
    {α : (constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)} :
    α ≤ henkinAxiomFinset P U ↔ ∀ p ∈ U, α ≤ henkinAxiom P p.1 p.2 := by
  let _ : SemilatticeInf ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberSemilatticeInf _
  let _ : OrderTop ((constColimit P (RichIdx P)).fiber (⊤_ (constColimit P (RichIdx P)).C)) :=
    (constColimit P (RichIdx P)).fiberOrderTop _
  exact Finset.le_inf_iff

/-- A primary morphism validating every individual Henkin axiom validates every finite conjunction
`henkinAxiomFinset P U`. -/
theorem top_le_app_henkinAxiomFinset {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j))
    (U : Finset (P.C × RichIdx P)) :
    R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
      s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiomFinset P U) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    rw [henkinAxiomFinset_empty, hs.map_top]
  | @insert p U _ ih =>
    rw [henkinAxiomFinset_insert, hs.map_inf]
    exact R.le_inf (hax p.1 p.2) ih

end HenkinAxiomFinset

/-! ### 2. The directed diagram `axiomDiagram P : Finset (P.C × RichIdx P) ⥤ Doctrine` -/

section AxiomDiagram

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

/-- Object `P̲^U` of the axiom-adjunction diagram `Δ : I ⥤ Doctrine` at `U ∈ I`. -/
abbrev axiomDiagramObj (U : Finset (P.C × RichIdx P)) :
    Doctrine.{max u w, max u v w, max u w} :=
  addAxiom (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Transition morphism `(id, f_{UV}) : P̲^U → P̲^V` for `U ⊆ V`. -/
@[expose] def axiomDiagramMap {U V : Finset (P.C × RichIdx P)} (_ : U ⊆ V) :
    Doctrine.Hom (axiomDiagramObj P U) (axiomDiagramObj P V) :=
  addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))

/-- Definitional formula for `axiomDiagramMap`. -/
theorem axiomDiagramMap_def {U V : Finset (P.C × RichIdx P)} (hUV : U ⊆ V) :
    axiomDiagramMap P hUV =
      addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
        (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V)) :=
  rfl

/-- Underlying fiber action of `axiomDiagramMap P hUV`. -/
@[simp] theorem axiomDiagramMap_app_val {U V : Finset (P.C × RichIdx P)} (hUV : U ⊆ V)
    (A : (constColimit P (RichIdx P)).C) (α : (axiomDiagramObj P U).fiber A) :
    ((axiomDiagramMap P hUV).app A α).1 =
      (constColimit P (RichIdx P)).inf A
        ((constColimit P (RichIdx P)).reindex (terminal.from A) (henkinAxiomFinset P V)) α.1 :=
  rfl

/-- `axiomDiagramMap` at reflexivity is the identity doctrine morphism. -/
theorem axiomDiagramMap_refl (U : Finset (P.C × RichIdx P)) :
    axiomDiagramMap P (Finset.Subset.refl U) = Doctrine.Hom.id (axiomDiagramObj P U) := by
  refine Doctrine.Hom.ext rfl (heq_of_eq ?_)
  funext A
  apply OrderHom.ext
  funext α
  exact addAxiomHom_app_of_le (constColimit P (RichIdx P)) (henkinAxiomFinset P U) A α

/-- `axiomDiagramMap` respects composition of finset inclusions. -/
theorem axiomDiagramMap_comp {U V W : Finset (P.C × RichIdx P)} (hUV : U ⊆ V) (hVW : V ⊆ W) :
    (axiomDiagramMap P hUV).comp (axiomDiagramMap P hVW) =
      axiomDiagramMap P (hUV.trans hVW) := by
  refine Doctrine.Hom.ext rfl (heq_of_eq ?_)
  funext A
  apply OrderHom.ext
  funext α
  apply Subtype.ext
  change (constColimit P (RichIdx P)).inf A
      ((constColimit P (RichIdx P)).reindex (terminal.from A) (henkinAxiomFinset P W))
      ((constColimit P (RichIdx P)).inf A
        ((constColimit P (RichIdx P)).reindex (terminal.from A) (henkinAxiomFinset P V)) α.1) =
    (constColimit P (RichIdx P)).inf A
      ((constColimit P (RichIdx P)).reindex (terminal.from A) (henkinAxiomFinset P W)) α.1
  have hle :
      (constColimit P (RichIdx P)).reindex (terminal.from A) (henkinAxiomFinset P W) ≤
        (constColimit P (RichIdx P)).reindex (terminal.from A) (henkinAxiomFinset P V) :=
    (constColimit P (RichIdx P)).reindex_mono (terminal.from A) (henkinAxiomFinset_anti P hVW)
  apply le_antisymm
  · exact (constColimit P (RichIdx P)).inf_le_inf le_rfl
      ((constColimit P (RichIdx P)).inf_le_right _ _)
  · exact (constColimit P (RichIdx P)).le_inf
      ((constColimit P (RichIdx P)).inf_le_left _ _)
      ((constColimit P (RichIdx P)).le_inf
        (((constColimit P (RichIdx P)).inf_le_left _ _).trans hle)
        ((constColimit P (RichIdx P)).inf_le_right _ _))

/-- The directed diagram `Δ : Finset (P.C × RichIdx P) ⥤ Doctrine` adjoining finite conjunctions
of Henkin axioms to `constColimit P (RichIdx P)`. -/
abbrev axiomDiagram :
    Finset (P.C × RichIdx P) ⥤ Doctrine.{max u w, max u v w, max u w} where
  obj U := axiomDiagramObj P U
  map h := axiomDiagramMap P h.le
  map_id U := axiomDiagramMap_refl P U
  map_comp f g := (axiomDiagramMap_comp P f.le g.le).symm

/-- Each object of `axiomDiagram P` is primary. -/
instance axiomDiagram_obj_isPrimary (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsPrimary :=
  addAxiom_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` has bottom elements whenever `P` does. -/
instance axiomDiagram_obj_hasBot [P.HasBot] (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).HasBot :=
  addAxiom_hasBot (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` is bounded whenever `P` is bounded. -/
instance axiomDiagram_obj_isBounded [P.IsBounded] (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsBounded :=
  Doctrine.isBounded_of_isPrimary_hasBot _

/-- Each object of `axiomDiagram P` has finite joins whenever `P` does. -/
instance axiomDiagram_obj_hasFiniteJoins [P.HasFiniteJoins] (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).HasFiniteJoins :=
  addAxiom_hasFiniteJoins (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` is implicative. -/
instance axiomDiagram_obj_isImplicative (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsImplicative :=
  addAxiom_isImplicative (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` is elementary whenever `P` is elementary. -/
instance axiomDiagram_obj_isElementary [P.IsElementary] (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsElementary :=
  addAxiom_isElementary (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` is existential. -/
instance axiomDiagram_obj_isExistential (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsExistential :=
  addAxiom_isExistential (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` is universal whenever `P` is universal. -/
instance axiomDiagram_obj_isUniversal [P.IsUniversal] (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsUniversal :=
  addAxiom_isUniversal (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Validity of `henkinAxiomFinset P U` under `addAxiomHom P̲ (henkinAxiomFinset P V)` for `U ⊆ V`.
-/
theorem top_le_addAxiomHom_henkinAxiomFinset {U V : Finset (P.C × RichIdx P)} (hUV : U ⊆ V) :
    (axiomDiagramObj P V).top
        ((addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V)).base.obj
          (⊤_ (constColimit P (RichIdx P)).C)) ≤
      (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V)).app
        (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiomFinset P U) := by
  rw [addAxiom_le_iff, addAxiom_top_val, addAxiomHom_app_val]
  have h1 : (constColimit P (RichIdx P)).reindex
      (terminal.from ((addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V)).base.obj
        (⊤_ (constColimit P (RichIdx P)).C))) (henkinAxiomFinset P V) =
      henkinAxiomFinset P V :=
    reindex_terminal_from_self (constColimit P (RichIdx P)) (henkinAxiomFinset P V)
  rw [h1, reindex_terminal_from_self]
  exact (constColimit P (RichIdx P)).le_inf le_rfl (henkinAxiomFinset_anti P hUV)

/-- Compatibility `(addAxiomHom P̲ φ_U).comp (axiomDiagramMap P hUV) = addAxiomHom P̲ φ_V`. -/
theorem addAxiomHom_comp_axiomDiagramMap {U V : Finset (P.C × RichIdx P)} (hUV : U ⊆ V) :
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P U)).comp
        (axiomDiagramMap P hUV) =
      addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V) :=
  addAxiomHom_comp_addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P hUV)

/-- Every transition morphism of `axiomDiagram P` is primary. -/
theorem axiomDiagramMap_isPrimary {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsPrimary :=
  addAxiomDesc_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

/-- Every transition morphism of `axiomDiagram P` preserves bottom elements. -/
theorem axiomDiagramMap_hasBot [P.HasBot] {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).HasBot :=
  addAxiomDesc_hasBot (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_hasBot (constColimit P (RichIdx P)) (henkinAxiomFinset P V))

/-- Every transition morphism of `axiomDiagram P` is bounded. -/
theorem axiomDiagramMap_isBounded [P.IsBounded] {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsBounded :=
  addAxiomDesc_isBounded (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isBounded (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

/-- Every transition morphism of `axiomDiagram P` preserves finite joins. -/
theorem axiomDiagramMap_hasFiniteJoins [P.HasFiniteJoins] {U V : Finset (P.C × RichIdx P)}
    (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).HasFiniteJoins := by
  have _ : P.IsHeyting := ⟨⟩
  exact addAxiomDesc_hasFiniteJoins (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_hasFiniteJoins (constColimit P (RichIdx P)) (henkinAxiomFinset P V))

/-- Every transition morphism of `axiomDiagram P` is implicative. -/
theorem axiomDiagramMap_isImplicative {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsImplicative :=
  addAxiomDesc_isImplicative (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isImplicative (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

/-- Every transition morphism of `axiomDiagram P` is elementary. -/
theorem axiomDiagramMap_isElementary [P.IsElementary] {U V : Finset (P.C × RichIdx P)}
    (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsElementary :=
  addAxiomDesc_isElementary (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isElementary (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

/-- Every transition morphism of `axiomDiagram P` is existential. -/
theorem axiomDiagramMap_isExistential {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsExistential :=
  addAxiomDesc_isExistential (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isExistential (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

/-- Every transition morphism of `axiomDiagram P` is universal. -/
theorem axiomDiagramMap_isUniversal [P.IsUniversal] {U V : Finset (P.C × RichIdx P)}
    (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsUniversal :=
  addAxiomDesc_isUniversal (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isUniversal (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

end AxiomDiagram

section AxiomDiagramHeytingBoolean

variable (P : Doctrine.{u, v, w})

/-- Each object of `axiomDiagram P` is Heyting whenever `P` is Heyting. -/
instance axiomDiagram_obj_isHeyting [P.IsHeyting] [P.IsExistential]
    (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsHeyting :=
  addAxiom_isHeyting (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Each object of `axiomDiagram P` is Boolean whenever `P` is Boolean. -/
instance axiomDiagram_obj_isBoolean [P.IsBoolean] [P.IsExistential]
    (U : Finset (P.C × RichIdx P)) :
    ((axiomDiagram P).obj U).IsBoolean :=
  addAxiom_isBoolean (constColimit P (RichIdx P)) (henkinAxiomFinset P U)

/-- Every transition morphism of `axiomDiagram P` is Heyting. -/
theorem axiomDiagramMap_isHeyting [P.IsHeyting] [P.IsExistential]
    {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsHeyting :=
  addAxiomDesc_isHeyting (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isHeyting (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

/-- Every transition morphism of `axiomDiagram P` is Boolean. -/
theorem axiomDiagramMap_isBoolean [P.IsBoolean] [P.IsExistential]
    {U V : Finset (P.C × RichIdx P)} (h : U ≤ V) :
    ((axiomDiagram P).map (homOfLE h)).IsBoolean :=
  addAxiomDesc_isBoolean (constColimit P (RichIdx P)) (henkinAxiomFinset P U)
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (addAxiomHom_isBoolean (constColimit P (RichIdx P)) (henkinAxiomFinset P V))
    (top_le_addAxiomHom_henkinAxiomFinset P h)

end AxiomDiagramHeytingBoolean

/-! ### 3. The rich completion `richCompletion P` (`P⃗`) and canonical morphisms (`rmk:recap`) -/

section RichCompletion

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

/-- The directed colimit doctrine `P⃗` obtained by adjoining all Henkin axioms to
`constColimit P (RichIdx P)`. -/
abbrev richCompletion : Doctrine.{max u w, max u v w, max u w} :=
  directedColimit (axiomDiagram P)

/-- The canonical doctrine morphism `(id, f⃗) : P̲ → P⃗` from `constColimit P (RichIdx P)` into
`richCompletion P`. -/
@[expose] def axiomColimitHom :
    Doctrine.Hom (constColimit P (RichIdx P)) (richCompletion P) :=
  (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj (axiomDiagram P) ∅)

/-- Definitional formula for `axiomColimitHom`. -/
theorem axiomColimitHom_def :
    axiomColimitHom P =
      (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
        (directedColimitInj (axiomDiagram P) ∅) :=
  rfl

/-- At every finset `U`, composing `addAxiomHom P̲ (henkinAxiomFinset P U)` with the `U`-th
colimit injection recovers `axiomColimitHom P`. -/
theorem addAxiomHom_comp_directedColimitInj (U : Finset (P.C × RichIdx P)) :
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P U)).comp
        (directedColimitInj (axiomDiagram P) U) =
      axiomColimitHom P := by
  let ιU : Doctrine.Hom (axiomDiagramObj P U) (richCompletion P) :=
    directedColimitInj (axiomDiagram P) U
  let ι0 : Doctrine.Hom (axiomDiagramObj P ∅) (richCompletion P) :=
    directedColimitInj (axiomDiagram P) ∅
  have h1 :
      (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
          (axiomDiagramMap P (Finset.empty_subset U)) =
        addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P U) :=
    addAxiomHom_comp_axiomDiagramMap P (Finset.empty_subset U)
  have h2 : (axiomDiagramMap P (Finset.empty_subset U)).comp ιU = ι0 :=
    directedColimitInj_comp (axiomDiagram P) (Finset.empty_subset U)
  calc (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P U)).comp ιU
      = ((addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
            (axiomDiagramMap P (Finset.empty_subset U))).comp ιU := by rw [h1]
    _ = (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
          ((axiomDiagramMap P (Finset.empty_subset U)).comp ιU) := Doctrine.Hom.comp_assoc _ _ _
    _ = (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp ι0 := by rw [h2]
    _ = axiomColimitHom P := rfl

/-- The composite canonical doctrine morphism `(F, f) : P → P⃗` of the corresponding result. -/
@[expose] def richCompletionHom : Doctrine.Hom P (richCompletion P) :=
  (constColimitHom P (RichIdx P)).comp (axiomColimitHom P)

/-- Definitional formula for `richCompletionHom`. -/
theorem richCompletionHom_def :
    richCompletionHom P = (constColimitHom P (RichIdx P)).comp (axiomColimitHom P) :=
  rfl

/-- `richCompletion P` is primary. -/
instance richCompletion_isPrimary : (richCompletion P).IsPrimary :=
  directedColimit_isPrimary (axiomDiagram P) (fun h ↦ axiomDiagramMap_isPrimary P h)

/-- `richCompletion P` has bottom elements whenever `P` does. -/
instance richCompletion_hasBot [P.HasBot] : (richCompletion P).HasBot :=
  directedColimit_hasBot (axiomDiagram P) (fun h ↦ axiomDiagramMap_hasBot P h)

/-- `richCompletion P` is bounded whenever `P` is bounded. -/
instance richCompletion_isBounded [P.IsBounded] : (richCompletion P).IsBounded :=
  directedColimit_isBounded (axiomDiagram P) (fun h ↦ axiomDiagramMap_isBounded P h)

/-- `richCompletion P` has finite joins whenever `P` does. -/
instance richCompletion_hasFiniteJoins [P.HasFiniteJoins] : (richCompletion P).HasFiniteJoins :=
  directedColimit_hasFiniteJoins (axiomDiagram P) (fun h ↦ axiomDiagramMap_hasFiniteJoins P h)

/-- `richCompletion P` is implicative. -/
instance richCompletion_isImplicative : (richCompletion P).IsImplicative :=
  directedColimit_isImplicative (axiomDiagram P) (fun h ↦ axiomDiagramMap_isImplicative P h)

/-- `richCompletion P` is elementary whenever `P` is elementary. -/
instance richCompletion_isElementary [P.IsElementary] : (richCompletion P).IsElementary :=
  directedColimit_isElementary (axiomDiagram P) (fun h ↦ axiomDiagramMap_isElementary P h)

/-- `richCompletion P` is existential. -/
instance richCompletion_isExistential : (richCompletion P).IsExistential :=
  directedColimit_isExistential (axiomDiagram P) (fun h ↦ axiomDiagramMap_isExistential P h)

/-- `richCompletion P` is universal whenever `P` is universal. -/
instance richCompletion_isUniversal [P.IsUniversal] : (richCompletion P).IsUniversal :=
  directedColimit_isUniversal (axiomDiagram P) (fun h ↦ axiomDiagramMap_isUniversal P h)

/-- `axiomColimitHom P` is primary. -/
theorem axiomColimitHom_isPrimary : (axiomColimitHom P).IsPrimary := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isPrimary (axiomDiagram P) (fun h ↦ axiomDiagramMap_isPrimary P h) ∅)

/-- `axiomColimitHom P` preserves bottom elements. -/
theorem axiomColimitHom_hasBot [P.HasBot] : (axiomColimitHom P).HasBot := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_hasBot (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_hasBot (axiomDiagram P) (fun h ↦ axiomDiagramMap_hasBot P h) ∅)

/-- `axiomColimitHom P` is bounded. -/
theorem axiomColimitHom_isBounded [P.IsBounded] : (axiomColimitHom P).IsBounded := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isBounded (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isBounded (axiomDiagram P) (fun h ↦ axiomDiagramMap_isBounded P h) ∅)

/-- `axiomColimitHom P` preserves finite joins. -/
theorem axiomColimitHom_hasFiniteJoins [P.HasFiniteJoins] :
    (axiomColimitHom P).HasFiniteJoins := by
  have _ : P.IsHeyting := ⟨⟩
  rw [axiomColimitHom_def]
  exact (addAxiomHom_hasFiniteJoins (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_hasFiniteJoins (axiomDiagram P)
      (fun h ↦ axiomDiagramMap_hasFiniteJoins P h) ∅)

/-- `axiomColimitHom P` is implicative. -/
theorem axiomColimitHom_isImplicative : (axiomColimitHom P).IsImplicative := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isImplicative (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isImplicative (axiomDiagram P)
      (fun h ↦ axiomDiagramMap_isImplicative P h) ∅)

/-- `axiomColimitHom P` is elementary. -/
theorem axiomColimitHom_isElementary [P.IsElementary] : (axiomColimitHom P).IsElementary := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isElementary (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isElementary (axiomDiagram P)
      (fun h ↦ axiomDiagramMap_isElementary P h) ∅)

/-- `axiomColimitHom P` is existential. -/
theorem axiomColimitHom_isExistential : (axiomColimitHom P).IsExistential := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isExistential (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isExistential (axiomDiagram P)
      (fun h ↦ axiomDiagramMap_isExistential P h) ∅)

/-- `axiomColimitHom P` is universal. -/
theorem axiomColimitHom_isUniversal [P.IsUniversal] : (axiomColimitHom P).IsUniversal := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isUniversal (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isUniversal (axiomDiagram P)
      (fun h ↦ axiomDiagramMap_isUniversal P h) ∅)

/-- `richCompletionHom P` is primary. -/
theorem richCompletionHom_isPrimary : (richCompletionHom P).IsPrimary :=
  (constColimitHom_isPrimary P (RichIdx P)).comp (axiomColimitHom_isPrimary P)

/-- `richCompletionHom P` preserves bottom elements. -/
theorem richCompletionHom_hasBot [P.HasBot] : (richCompletionHom P).HasBot :=
  (constColimitHom_hasBot P (RichIdx P)).comp (axiomColimitHom_hasBot P)

/-- `richCompletionHom P` is bounded. -/
theorem richCompletionHom_isBounded [P.IsBounded] : (richCompletionHom P).IsBounded :=
  (constColimitHom_isBounded P (RichIdx P)).comp (axiomColimitHom_isBounded P)

/-- `richCompletionHom P` preserves finite joins. -/
theorem richCompletionHom_hasFiniteJoins [P.HasFiniteJoins] :
    (richCompletionHom P).HasFiniteJoins :=
  (constColimitHom_hasFiniteJoins P (RichIdx P)).comp (axiomColimitHom_hasFiniteJoins P)

/-- `richCompletionHom P` is implicative. -/
theorem richCompletionHom_isImplicative : (richCompletionHom P).IsImplicative :=
  (constColimitHom_isImplicative P (RichIdx P)).comp (axiomColimitHom_isImplicative P)

/-- `richCompletionHom P` is elementary. -/
theorem richCompletionHom_isElementary [P.IsElementary] : (richCompletionHom P).IsElementary :=
  (constColimitHom_isElementary P (RichIdx P)).comp (axiomColimitHom_isElementary P)

/-- `richCompletionHom P` is existential. -/
theorem richCompletionHom_isExistential : (richCompletionHom P).IsExistential :=
  (constColimitHom_isExistential P (RichIdx P)).comp (axiomColimitHom_isExistential P)

/-- `richCompletionHom P` is universal. -/
theorem richCompletionHom_isUniversal [P.IsUniversal] : (richCompletionHom P).IsUniversal :=
  (constColimitHom_isUniversal P (RichIdx P)).comp (axiomColimitHom_isUniversal P)

end RichCompletion

section RichCompletionHeytingBoolean

variable (P : Doctrine.{u, v, w})

/-- `richCompletion P` is Heyting whenever `P` is Heyting. -/
instance richCompletion_isHeyting [P.IsHeyting] [P.IsExistential] :
    (richCompletion P).IsHeyting :=
  directedColimit_isHeyting (axiomDiagram P) (fun h ↦ axiomDiagramMap_isHeyting P h)

/-- `richCompletion P` is Boolean whenever `P` is Boolean. -/
instance richCompletion_isBoolean [P.IsBoolean] [P.IsExistential] :
    (richCompletion P).IsBoolean :=
  directedColimit_isBoolean (axiomDiagram P) (fun h ↦ axiomDiagramMap_isBoolean P h)

/-- `axiomColimitHom P` is Heyting. -/
theorem axiomColimitHom_isHeyting [P.IsHeyting] [P.IsExistential] :
    (axiomColimitHom P).IsHeyting := by
  rw [axiomColimitHom_def]
  exact (addAxiomHom_isHeyting (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).comp
    (directedColimitInj_isHeyting (axiomDiagram P) (fun h ↦ axiomDiagramMap_isHeyting P h) ∅)

/-- `axiomColimitHom P` is Boolean. -/
theorem axiomColimitHom_isBoolean [P.IsBoolean] [P.IsExistential] :
    (axiomColimitHom P).IsBoolean :=
  axiomColimitHom_isHeyting P

/-- `richCompletionHom P` is Heyting. -/
theorem richCompletionHom_isHeyting [P.IsHeyting] [P.IsExistential] :
    (richCompletionHom P).IsHeyting :=
  (constColimitHom_isHeyting P (RichIdx P)).comp (axiomColimitHom_isHeyting P)

/-- `richCompletionHom P` is Boolean. -/
theorem richCompletionHom_isBoolean [P.IsBoolean] [P.IsExistential] :
    (richCompletionHom P).IsBoolean :=
  richCompletionHom_isHeyting P

end RichCompletionHeytingBoolean

/-! ### 4. Explicit base-category and fiber characterization of `richCompletion P` -/

section BaseAndFiberCharacterization

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

/-- Object action of `axiomColimitHom P` equals `colimObjMk (axiomDiagram P) ∅`. -/
theorem axiomColimitHom_base_obj (X : (constColimit P (RichIdx P)).C) :
    (axiomColimitHom P).base.obj X = colimObjMk (axiomDiagram P) ∅ X :=
  rfl

/-- Morphism action of `axiomColimitHom P` equals `colimHomMk (axiomDiagram P) ∅`. -/
theorem axiomColimitHom_base_map {X Y : (constColimit P (RichIdx P)).C} (f : X ⟶ Y) :
    (axiomColimitHom P).base.map f = colimHomMk (axiomDiagram P) ∅ f :=
  rfl

/-- Every `colimObjMk (axiomDiagram P) U X` agrees with `(axiomColimitHom P).base.obj X`. -/
@[simp] theorem colimObjMk_axiomDiagram (U : Finset (P.C × RichIdx P))
    (X : (constColimit P (RichIdx P)).C) :
    colimObjMk (axiomDiagram P) U X = (axiomColimitHom P).base.obj X :=
  colimObjMk_map_obj (axiomDiagram P) (Finset.empty_subset U) X

/-- `(axiomColimitHom P).base.obj` is surjective onto `(richCompletion P).C`. -/
theorem axiomColimitHom_base_obj_surjective :
    Function.Surjective (axiomColimitHom P).base.obj := by
  intro x
  obtain ⟨U, X, rfl⟩ := colimObj_exists_rep (axiomDiagram P) x
  exact ⟨X, (colimObjMk_axiomDiagram P U X).symm⟩

/-- `(axiomColimitHom P).base.obj` is injective. -/
theorem axiomColimitHom_base_obj_injective :
    Function.Injective (axiomColimitHom P).base.obj := by
  intro X Y h
  have h' := (colimObjMk_eq_iff (axiomDiagram P) (i := ∅) (j := ∅) X Y).mp h
  rcases h' with ⟨_, _, _, heq⟩
  exact heq

/-- `(richCompletionHom P).base.obj` is surjective onto `(richCompletion P).C`. -/
theorem richCompletionHom_base_obj_surjective :
    Function.Surjective (richCompletionHom P).base.obj :=
  (axiomColimitHom_base_obj_surjective P).comp (constColimObj_surjective P (RichIdx P))

/-- `(richCompletionHom P).base.obj` is injective. -/
theorem richCompletionHom_base_obj_injective :
    Function.Injective (richCompletionHom P).base.obj :=
  (axiomColimitHom_base_obj_injective P).comp (constColimObj_injective P (RichIdx P))

/-- Bijection between the objects of `(constColimit P (RichIdx P)).C` and `(richCompletion P).C`.
-/
def axiomColimitObjEquiv : (constColimit P (RichIdx P)).C ≃ (richCompletion P).C :=
  Equiv.ofBijective (axiomColimitHom P).base.obj
    ⟨axiomColimitHom_base_obj_injective P, axiomColimitHom_base_obj_surjective P⟩

@[simp] theorem axiomColimitObjEquiv_apply (X : (constColimit P (RichIdx P)).C) :
    axiomColimitObjEquiv P X = (axiomColimitHom P).base.obj X := by
  rfl

/-- Bijection between the objects of `P.C` and `(richCompletion P).C`. -/
def richCompletionObjEquiv : P.C ≃ (richCompletion P).C :=
  Equiv.ofBijective (richCompletionHom P).base.obj
    ⟨richCompletionHom_base_obj_injective P, richCompletionHom_base_obj_surjective P⟩

@[simp] theorem richCompletionObjEquiv_apply (A : P.C) :
    richCompletionObjEquiv P A = (richCompletionHom P).base.obj A := by
  rfl

/-- `(axiomColimitHom P).base.map` is injective on every hom-set. -/
theorem axiomColimitHom_base_map_injective {X Y : (constColimit P (RichIdx P)).C} :
    Function.Injective (fun f : X ⟶ Y ↦ (axiomColimitHom P).base.map f) := by
  intro f g h
  have h' := (colimHomMk_eq_iff_same (axiomDiagram P) ∅ f g).mp h
  rcases h' with ⟨_, _, heq⟩
  exact heq

/-- `(axiomColimitHom P).base.map` is surjective on every hom-set. -/
theorem axiomColimitHom_base_map_surjective {X Y : (constColimit P (RichIdx P)).C} :
    Function.Surjective (fun f : X ⟶ Y ↦ (axiomColimitHom P).base.map f) := by
  intro g
  change colimObjMk (axiomDiagram P) ∅ X ⟶ colimObjMk (axiomDiagram P) ∅ Y at g
  obtain ⟨U, hU, f, hg⟩ := colimHom_exists_rep_same (axiomDiagram P) (k := ∅) g
  let f' : X ⟶ Y := f
  refine ⟨f', ?_⟩
  have hm := colimHomMk_map (axiomDiagram P) hU f'
  change colimHomMk (axiomDiagram P) U f = _ at hm
  change colimHomMk (axiomDiagram P) ∅ f' = g
  rw [hg, hm]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- `(axiomColimitHom P).base.map` is bijective on every hom-set. -/
theorem axiomColimitHom_base_map_bijective {X Y : (constColimit P (RichIdx P)).C} :
    Function.Bijective (fun f : X ⟶ Y ↦ (axiomColimitHom P).base.map f) :=
  ⟨axiomColimitHom_base_map_injective P, axiomColimitHom_base_map_surjective P⟩

/-- `(axiomColimitHom P).base` is fully faithful. -/
def axiomColimitHom_base_fullyFaithful : (axiomColimitHom P).base.FullyFaithful where
  preimage g := (axiomColimitHom_base_map_surjective P g).choose
  map_preimage g := (axiomColimitHom_base_map_surjective P g).choose_spec
  preimage_map f :=
    axiomColimitHom_base_map_injective P
      (axiomColimitHom_base_map_surjective P ((axiomColimitHom P).base.map f)).choose_spec

/-- `(axiomColimitHom P).base` is an equivalence of categories (in fact an isomorphism on objects
and morphisms). -/
instance axiomColimitHom_base_isEquivalence : (axiomColimitHom P).base.IsEquivalence where
  faithful := (axiomColimitHom_base_fullyFaithful P).faithful
  full := (axiomColimitHom_base_fullyFaithful P).full
  essSurj := ⟨fun x ↦ ⟨(axiomColimitObjEquiv P).symm x,
    ⟨eqToIso ((axiomColimitObjEquiv P).apply_symm_apply x)⟩⟩⟩

/-- Every predicate in `(richCompletion P).fiber ((axiomColimitHom P).base.obj X)` lies in the
image of `(axiomColimitHom P).app X` (`[α, U] = [α, ∅]`, the construction). -/
theorem axiomColimitHom_app_surjective (X : (constColimit P (RichIdx P)).C) :
    Function.Surjective ((axiomColimitHom P).app X) := by
  intro u
  obtain ⟨U, hU, α, rfl⟩ := colimFiber_exists_rep (axiomDiagram P) ∅ X u
  let a : (constColimit P (RichIdx P)).fiber X := α.1
  have ha : a ≤ (constColimit P (RichIdx P)).reindex (terminal.from X) (henkinAxiomFinset P U) :=
    α.2
  refine ⟨a, ?_⟩
  let β : ((axiomDiagram P).obj ∅).fiber X :=
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).app X a
  have hβ : ((axiomDiagram P).map (homOfLE hU)).app X β = α := by
    apply Subtype.ext
    change (((axiomDiagram P).map (homOfLE hU)).app X β).1 = a
    rw [axiomDiagramMap_app_val]
    have hβval : β.1 = a := by
      change ((addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).app X a).1 = a
      rw [addAxiomHom_app_val, henkinAxiomFinset_empty, (constColimit P (RichIdx P)).reindex_top,
        (constColimit P (RichIdx P)).top_inf]
    rw [hβval]
    exact le_antisymm ((constColimit P (RichIdx P)).inf_le_right _ _)
      ((constColimit P (RichIdx P)).le_inf ha le_rfl)
  change colimFiberMk (axiomDiagram P) ∅ X β = _
  rw [← colimFiberMk_map (axiomDiagram P) hU X β, hβ]

/-- Explicit characterization of the fiber order in `richCompletion P` on representatives from
`constColimit P (RichIdx P)`. -/
theorem axiomColimitHom_app_le_iff (X : (constColimit P (RichIdx P)).C)
    (α β : (constColimit P (RichIdx P)).fiber X) :
    (axiomColimitHom P).app X α ≤ (axiomColimitHom P).app X β ↔
      ∃ U : Finset (P.C × RichIdx P),
        (constColimit P (RichIdx P)).inf X
          ((constColimit P (RichIdx P)).reindex (terminal.from X) (henkinAxiomFinset P U)) α ≤
          β := by
  let α0 : ((axiomDiagram P).obj ∅).fiber X :=
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).app X α
  let β0 : ((axiomDiagram P).obj ∅).fiber X :=
    (addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).app X β
  change colimFiberMk (axiomDiagram P) ∅ X α0 ≤ colimFiberMk (axiomDiagram P) ∅ X β0 ↔ _
  rw [colimFiberMk_le_iff]
  have hα0 : α0.1 = α := by
    change ((addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).app X α).1 = α
    rw [addAxiomHom_app_val, henkinAxiomFinset_empty, (constColimit P (RichIdx P)).reindex_top,
      (constColimit P (RichIdx P)).top_inf]
  have hβ0 : β0.1 = β := by
    change ((addAxiomHom (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅)).app X β).1 = β
    rw [addAxiomHom_app_val, henkinAxiomFinset_empty, (constColimit P (RichIdx P)).reindex_top,
      (constColimit P (RichIdx P)).top_inf]
  constructor
  · rintro ⟨U, hU, hle⟩
    rw [addAxiom_le_iff, axiomDiagramMap_app_val, axiomDiagramMap_app_val, hα0, hβ0] at hle
    exact ⟨U, hle.trans ((constColimit P (RichIdx P)).inf_le_right _ _)⟩
  · rintro ⟨U, hle⟩
    refine ⟨U, Finset.empty_subset U, ?_⟩
    rw [addAxiom_le_iff, axiomDiagramMap_app_val, axiomDiagramMap_app_val, hα0, hβ0]
    exact (constColimit P (RichIdx P)).le_inf ((constColimit P (RichIdx P)).inf_le_left _ _) hle

/-- Consistency criterion for `richCompletion P`: `⊤ ≤ ⊥` in the terminal fiber of
`richCompletion P` iff some finite conjunction of Henkin axioms lies below `⊥` in `P̲(⊤)`. -/
theorem richCompletion_top_le_bot_iff [P.HasBot] :
    (richCompletion P).top (⊤_ (richCompletion P).C) ≤
        (richCompletion P).bot (⊤_ (richCompletion P).C) ↔
      ∃ U : Finset (P.C × RichIdx P),
        henkinAxiomFinset P U ≤
          (constColimit P (RichIdx P)).bot (⊤_ (constColimit P (RichIdx P)).C) := by
  let e : (axiomColimitHom P).base.obj (⊤_ (constColimit P (RichIdx P)).C) ≅
      ⊤_ (richCompletion P).C :=
    (colimTerminalIso (axiomDiagram P) ∅).symm
  rw [← reindex_iso_le_iff_local e, (richCompletion P).reindex_top,
    (richCompletion P).reindex_bot, ← (axiomColimitHom_isPrimary P).map_top,
    ← (axiomColimitHom_hasBot P).map_bot, axiomColimitHom_app_le_iff]
  refine exists_congr fun U ↦ ?_
  rw [reindex_terminal_from_self (constColimit P (RichIdx P)),
    (constColimit P (RichIdx P)).inf_top]

/-- Every Henkin axiom `henkinAxiom P B j` becomes the top element in `richCompletion P`. -/
theorem axiomColimitHom_henkinAxiom_eq_top (B : P.C) (j : RichIdx P) :
    (axiomColimitHom P).app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j) =
      (richCompletion P).top
        ((axiomColimitHom P).base.obj (⊤_ (constColimit P (RichIdx P)).C)) := by
  apply le_antisymm ((richCompletion P).le_top _)
  rw [← (axiomColimitHom_isPrimary P).map_top, axiomColimitHom_app_le_iff]
  refine ⟨{(B, j)}, ?_⟩
  rw [henkinAxiomFinset_singleton, reindex_terminal_from_self (constColimit P (RichIdx P)),
    (constColimit P (RichIdx P)).inf_top]

end BaseAndFiberCharacterization

/-! ### 5. Universal property of `richCompletion P` out of `constColimit P (RichIdx P)` -/

section UniversalProperty

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

private lemma axiomColimitCocone_compat {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j))
    {U V : Finset (P.C × RichIdx P)} (hUV : U ≤ V) :
    ((axiomDiagram P).map (homOfLE hUV)).comp
        (addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P V) s) =
      addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s := by
  apply addAxiomDesc_unique
  rw [← Doctrine.Hom.comp_assoc, addAxiomHom_comp_axiomDiagramMap P hUV]
  exact addAxiomHom_comp_addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P V) s hs
    (top_le_app_henkinAxiomFinset P s hs hax V)

/-- Universal mediating morphism `richCompletion P → R` induced by any primary morphism
`s : constColimit P (RichIdx P) → R` validating every Henkin axiom `henkinAxiom P B j`. -/
def axiomColimitDesc {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    Doctrine.Hom (richCompletion P) R :=
  directedColimitDesc (axiomDiagram P) R
    (fun U ↦ addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s)
    (fun hUV ↦ axiomColimitCocone_compat P s hs hax hUV)

/-- Factorization identity `(axiomColimitHom P).comp (axiomColimitDesc P s hs hax) = s`. -/
@[simp] theorem axiomColimitHom_comp_desc {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitHom P).comp (axiomColimitDesc P s hs hax) = s := by
  rw [axiomColimitHom_def, Doctrine.Hom.comp_assoc, axiomColimitDesc,
    directedColimitInj_comp_desc]
  exact addAxiomHom_comp_addAxiomDesc (constColimit P (RichIdx P)) (henkinAxiomFinset P ∅) s hs
    (top_le_app_henkinAxiomFinset P s hs hax ∅)

/-- Uniqueness of the universal factorization `axiomColimitDesc P s hs hax`. -/
theorem axiomColimitDesc_unique {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j))
    (g : Doctrine.Hom (richCompletion P) R) (hg : (axiomColimitHom P).comp g = s) :
    g = axiomColimitDesc P s hs hax := by
  apply directedColimitDesc_unique
  intro U
  apply addAxiomDesc_unique
  rw [← Doctrine.Hom.comp_assoc, addAxiomHom_comp_directedColimitInj P U, hg]

/-- `axiomColimitDesc` is primary. -/
theorem axiomColimitDesc_isPrimary {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs hax).IsPrimary :=
  directedColimitDesc_isPrimary (axiomDiagram P) (fun h ↦ axiomDiagramMap_isPrimary P h) R _ _
    fun U ↦ addAxiomDesc_isPrimary (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs
      (top_le_app_henkinAxiomFinset P s hs hax U)

/-- `axiomColimitDesc` preserves bottom elements whenever `s` does. -/
theorem axiomColimitDesc_hasBot [P.HasBot] {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.HasBot]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary) (hsb : s.HasBot)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs hax).HasBot :=
  directedColimitDesc_hasBot (axiomDiagram P) (fun h ↦ axiomDiagramMap_hasBot P h) R _ _
    fun U ↦ addAxiomDesc_hasBot (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hsb

/-- `axiomColimitDesc` is bounded whenever `s` is bounded. -/
theorem axiomColimitDesc_isBounded [P.IsBounded] {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    [R.IsBounded] (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hsb : s.IsBounded)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs hax).IsBounded :=
  directedColimitDesc_isBounded (axiomDiagram P) (fun h ↦ axiomDiagramMap_isBounded P h) R _ _
    fun U ↦ addAxiomDesc_isBounded (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs hsb
      (top_le_app_henkinAxiomFinset P s hs hax U)

/-- `axiomColimitDesc` preserves finite joins whenever `s` does. -/
theorem axiomColimitDesc_hasFiniteJoins [P.HasFiniteJoins] {R : Doctrine.{u', v', w'}}
    [R.IsPrimary] [R.HasFiniteJoins] (s : Doctrine.Hom (constColimit P (RichIdx P)) R)
    (hs : s.IsPrimary) (hsj : s.HasFiniteJoins)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs hax).HasFiniteJoins :=
  directedColimitDesc_hasFiniteJoins (axiomDiagram P)
    (fun h ↦ axiomDiagramMap_hasFiniteJoins P h) R _ _
    fun U ↦ addAxiomDesc_hasFiniteJoins (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hsj

/-- `axiomColimitDesc` is implicative whenever `s` is implicative. -/
theorem axiomColimitDesc_isImplicative {R : Doctrine.{u', v', w'}} [R.IsImplicative]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsImplicative)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs.toIsPrimary hax).IsImplicative :=
  directedColimitDesc_isImplicative (axiomDiagram P)
    (fun h ↦ axiomDiagramMap_isImplicative P h) R _ _
    fun U ↦ addAxiomDesc_isImplicative (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs
      (top_le_app_henkinAxiomFinset P s hs.toIsPrimary hax U)

/-- `axiomColimitDesc` is elementary whenever `s` is elementary. -/
theorem axiomColimitDesc_isElementary [P.IsElementary] {R : Doctrine.{u', v', w'}}
    [R.IsElementary] (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsElementary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs.toIsPrimary hax).IsElementary :=
  directedColimitDesc_isElementary (axiomDiagram P)
    (fun h ↦ axiomDiagramMap_isElementary P h) R _ _
    fun U ↦ addAxiomDesc_isElementary (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs
      (top_le_app_henkinAxiomFinset P s hs.toIsPrimary hax U)

/-- `axiomColimitDesc` is existential whenever `s` is existential. -/
theorem axiomColimitDesc_isExistential {R : Doctrine.{u', v', w'}} [R.IsExistential]
    (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsExistential)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs.toIsPrimary hax).IsExistential :=
  directedColimitDesc_isExistential (axiomDiagram P)
    (fun h ↦ axiomDiagramMap_isExistential P h) R _ _
    fun U ↦ addAxiomDesc_isExistential (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs
      (top_le_app_henkinAxiomFinset P s hs.toIsPrimary hax U)

/-- `axiomColimitDesc` is universal whenever `s` is primary and universal. -/
theorem axiomColimitDesc_isUniversal [P.IsUniversal] {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    [R.IsUniversal] (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsPrimary)
    (hsu : s.IsUniversal)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs hax).IsUniversal :=
  directedColimitDesc_isUniversal (axiomDiagram P) (fun h ↦ axiomDiagramMap_isUniversal P h) R _ _
    fun U ↦ addAxiomDesc_isUniversal (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs hsu
      (top_le_app_henkinAxiomFinset P s hs hax U)

end UniversalProperty

section UniversalPropertyHeytingBoolean

variable (P : Doctrine.{u, v, w})

/-- `axiomColimitDesc` is Heyting whenever `s` is Heyting. -/
theorem axiomColimitDesc_isHeyting [P.IsHeyting] [P.IsExistential] {R : Doctrine.{u', v', w'}}
    [R.IsHeyting] (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsHeyting)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs.toIsPrimary hax).IsHeyting :=
  directedColimitDesc_isHeyting (axiomDiagram P) (fun h ↦ axiomDiagramMap_isHeyting P h) R _ _
    fun U ↦ addAxiomDesc_isHeyting (constColimit P (RichIdx P)) (henkinAxiomFinset P U) s hs
      (top_le_app_henkinAxiomFinset P s hs.toIsPrimary hax U)

/-- `axiomColimitDesc` is Boolean whenever `s` is Boolean. -/
theorem axiomColimitDesc_isBoolean [P.IsBoolean] [P.IsExistential] {R : Doctrine.{u', v', w'}}
    [R.IsBoolean] (s : Doctrine.Hom (constColimit P (RichIdx P)) R) (hs : s.IsBoolean)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        s.app (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j)) :
    (axiomColimitDesc P s hs.toIsPrimary hax).IsBoolean :=
  axiomColimitDesc_isHeyting P s hs hax

end UniversalPropertyHeytingBoolean

/-! ### 6. Richness of `richCompletion P` (Theorem 3.11) -/

section Richness

/-- For every implicational existential doctrine `P`, the Henkin
axiom colimit `richCompletion P` (`P⃗`) is rich. -/
theorem richCompletion_isRich (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential] :
    IsRich (richCompletion P) := by
  rw [isRich_iff]
  intro A σ
  obtain ⟨B, rfl⟩ := richCompletionHom_base_obj_surjective P A
  let Pbar := constColimit P (RichIdx P)
  let Bbar : Pbar.C := constColimObj P (RichIdx P) B
  let ι : Doctrine.Hom Pbar (richCompletion P) := axiomColimitHom P
  have _ : PreservesFiniteProducts ι.base := ι.preservesFiniteProducts
  change (richCompletion P).fiber (ι.base.obj Bbar) at σ
  obtain ⟨φ, rfl⟩ := axiomColimitHom_app_surjective P Bbar σ
  obtain ⟨j, rfl⟩ := enumConstFiber_surjective P B φ
  let c : ⊤_ Pbar.C ⟶ Bbar := constColimitConst P (RichIdx P) B (witnessIdx P B j)
  let t : ι.base.obj (⊤_ Pbar.C) ⟶ ⊤_ (richCompletion P).C := terminalComparison ι.base
  have _ : IsIso t := inferInstanceAs (IsIso (terminalComparison ι.base))
  change ∃ d : ⊤_ (richCompletion P).C ⟶ ι.base.obj Bbar,
    (richCompletion P).existsQuant (⊤_ (richCompletion P).C) (ι.base.obj Bbar)
        ((richCompletion P).reindex prod.snd (ι.app Bbar (enumConstFiber P B j))) ≤
      (richCompletion P).reindex d (ι.app Bbar (enumConstFiber P B j))
  refine ⟨inv t ≫ ι.base.map c, ?_⟩
  rw [← reindex_iso_le_iff_local (asIso t), asIso_hom]
  have hrhs :
      (richCompletion P).reindex t
          ((richCompletion P).reindex (inv t ≫ ι.base.map c)
            (ι.app Bbar (enumConstFiber P B j))) =
        ι.app (⊤_ Pbar.C) (Pbar.reindex c (enumConstFiber P B j)) := by
    rw [← (richCompletion P).reindex_comp, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      ← ι.app_reindex]
  have hlhs :
      (richCompletion P).reindex t
          ((richCompletion P).existsQuant (⊤_ (richCompletion P).C) (ι.base.obj Bbar)
            ((richCompletion P).reindex prod.snd (ι.app Bbar (enumConstFiber P B j)))) =
        ι.app (⊤_ Pbar.C)
          (Pbar.existsQuant (⊤_ Pbar.C) Bbar (Pbar.reindex prod.snd (enumConstFiber P B j))) := by
    have hprod : inv (prodComparison ι.base (⊤_ Pbar.C) Bbar) ≫
        ι.base.map (prod.snd : (⊤_ Pbar.C) ⨯ Bbar ⟶ Bbar) = prod.snd := by
      rw [IsIso.inv_comp_eq, prodComparison_snd]
    rw [← (richCompletion P).existsQuant_reindex_map_id, ← (richCompletion P).reindex_comp,
      prod.map_snd, Category.comp_id, (axiomColimitHom_isExistential P).map_exists,
      ι.app_reindex, ← (richCompletion P).reindex_comp, hprod]
  rw [hlhs, hrhs]
  have htop :
      (richCompletion P).top (ι.base.obj (⊤_ Pbar.C)) ≤
        (richCompletion P).imp (ι.base.obj (⊤_ Pbar.C))
          (ι.app (⊤_ Pbar.C)
            (Pbar.existsQuant (⊤_ Pbar.C) Bbar (Pbar.reindex prod.snd (enumConstFiber P B j))))
          (ι.app (⊤_ Pbar.C) (Pbar.reindex c (enumConstFiber P B j))) := by
    rw [← (axiomColimitHom_isImplicative P).map_imp, ← henkinAxiom_eq_imp P B j,
      axiomColimitHom_henkinAxiom_eq_top P B j]
  rw [(richCompletion P).le_imp_iff, (richCompletion P).top_inf] at htop
  exact htop

end Richness

end Papers.arxiv_2310_08374
