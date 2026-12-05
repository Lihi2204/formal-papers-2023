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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Papers.arxiv_2301_12912.CategoryRewriting
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.IntervalCases

/-!
# Simple Directed Graphs and Double Pullback Rewriting (Section 3 Caveat 2c & Section 6)

This module formalizes the category `SimpleDirGraph` of simple directed graphs (built directly on
Mathlib's `Digraph V`), the non-uniqueness of pushout complements for monic rules in
`SimpleDirGraph` (Section 3, Caveat 2), and the Section 6 comparison with Bauderon's double
pullback rewriting (DPU) approach (`[3, 4]`) from Overbeek and Endrullis, *"A PBPO+ Graph
Rewriting Tutorial"* (`arXiv:2301.12912`).

## Main definitions

* `SimpleDirGraph`, `SimpleDirGraph.Hom`, `Category SimpleDirGraph`: the category `SimpleGraph`
  of simple directed graphs (`(V, E)` with `E ⊆ V × V`, i.e., `Digraph V`).
* `bauderonAlphabet`, `IsVRRule`, `bauderonPatternSink`, `IsBauderonOccurrence`: Bauderon's
  alphabet graph `A` (`[3, Definition 6]`), VR-rules (`[3, Definition 8]`), and constrained
  occurrences (`[3, Definition 15]`).
* `bauderonAddLoopRule`, `pbpoAddLoopRule`: the loop-addition DPU rule of Section 6 Observation 1
  and the corresponding deterministic `PBPO+` rule in `SimpleDirGraph`.

## Main results

* `non_unique_pushoutComplement_simpleDirGraph_mono`: Section 3 Caveat 2 — in `SimpleDirGraph`,
  even for monic `l : K ↣ L` and monic `m : L ↣ G`, pushout complements are not unique up to
  isomorphism.
* `dpu_set_three_to_two`: Section 6 Set example — concrete `DPUStep` in `Type u` replacing a
  3-element pattern by a 2-element pattern while preserving a 2-element context.
* `bauderon_dpu_nondeterministic`: Section 6 Observation 1 — `bauderonAddLoopRule` is a VR-rule
  with a valid Bauderon occurrence `m : singleVertex ⟶ L`, yet admits two pullback complements
  yielding non-isomorphic rewrite results `H₁` (no loop) and `H₂` (with loop).
* `pbpo_add_loop_deterministic`: contrast with `PBPO+` — `pbpoAddLoopRule` rewrites
  `singleVertex` deterministically (up to isomorphism) to the looped singleton `terminalObj`.
* `simpleDirGraph_over_terminal_equiv`: Section 6 (`[4]`) — `Over (terminal SimpleDirGraph) ≌
  SimpleDirGraph`, via Mathlib's `Over.equivalenceOfIsTerminal`.
* `dpuStep_simpleDirGraph_initial_self`: Section 6 (`[4]`) — because `SimpleDirGraph` has strict
  initial objects, every `DPURule` rewrites the empty graph to itself under unconstrained
  pullback-complement occurrences.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe u

section SimpleDirGraphCategory

/-- A simple directed graph `(V, E)` with `E ⊆ V × V`, packaged over Mathlib's `Digraph V`
(Section 6). -/
structure SimpleDirGraph : Type (u + 1) where
  /-- Vertex type. -/
  V : Type u
  /-- Directed adjacency relation (`E ⊆ V × V`). -/
  graph : Digraph V

namespace SimpleDirGraph

/-- A homomorphism of simple directed graphs preserves adjacency. -/
@[ext]
structure Hom (G H : SimpleDirGraph.{u}) : Type u where
  /-- Map on vertices. -/
  toV : G.V → H.V
  /-- Preservation of directed edges. -/
  map_adj : ∀ {u v : G.V}, G.graph.Adj u v → H.graph.Adj (toV u) (toV v)

instance : Category SimpleDirGraph.{u} where
  Hom G H := Hom G H
  id _ := ⟨id, fun h ↦ h⟩
  comp f g := ⟨g.toV ∘ f.toV, fun h ↦ g.map_adj (f.map_adj h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext]
theorem hom_ext {G H : SimpleDirGraph.{u}} {f g : G ⟶ H} (hV : f.toV = g.toV) : f = g := by
  cases f
  cases g
  cases hV
  rfl

@[simp]
theorem id_toV (G : SimpleDirGraph.{u}) : (𝟙 G : G ⟶ G).toV = id := by rfl

@[simp]
theorem comp_toV {G H K : SimpleDirGraph.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).toV = g.toV ∘ f.toV := by rfl

/-- The empty simple directed graph. -/
@[expose]
def empty : SimpleDirGraph.{u} where
  V := PEmpty
  graph := ⊥

/-- The terminal simple directed graph: a single vertex with a self-loop. -/
@[expose]
def terminalObj : SimpleDirGraph.{u} where
  V := PUnit
  graph := ⊤

/-- A single vertex with no self-loop. -/
@[expose]
def singleVertex : SimpleDirGraph.{u} where
  V := PUnit
  graph := ⊥

/-- Two discrete vertices (`0`, `1`) with no edges. -/
@[expose]
def twoDiscrete : SimpleDirGraph.{u} where
  V := ULift (Fin 2)
  graph := ⊥

/-- Two vertices (`0`, `1`) with a single directed edge `0 → 1`. -/
@[expose]
def singleEdge : SimpleDirGraph.{u} where
  V := ULift (Fin 2)
  graph := ⟨fun u v ↦ u.down = 0 ∧ v.down = 1⟩

/-- `empty` is initial in `SimpleDirGraph`. -/
def isInitialEmpty : IsInitial empty.{u} :=
  IsInitial.ofUniqueHom
    (fun _ ↦ ⟨PEmpty.elim, fun {u _} _ ↦ PEmpty.elim u⟩)
    (fun _ _ ↦ by ext x; exact PEmpty.elim x)

instance : HasInitial SimpleDirGraph.{u} := isInitialEmpty.hasInitial

/-- `terminalObj` (one vertex with a loop) is terminal in `SimpleDirGraph`. -/
def isTerminalObj : IsTerminal terminalObj.{u} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨fun _ ↦ PUnit.unit, fun _ ↦ trivial⟩)
    (fun _ _ ↦ by ext _; rfl)

instance : HasTerminal SimpleDirGraph.{u} := isTerminalObj.hasTerminal

instance : HasStrictInitialObjects SimpleDirGraph.{u} :=
  hasStrictInitialObjects_of_initial_is_strict fun A f ↦ by
    let eI : (⊥_ SimpleDirGraph.{u}) ≅ empty := initialIsInitial.uniqueUpToIso isInitialEmpty
    let g : A ⟶ empty := f ≫ eI.hom
    have hV : IsEmpty A.V := ⟨fun v ↦ PEmpty.elim (g.toV v)⟩
    let inv : (⊥_ SimpleDirGraph.{u}) ⟶ A := initial.to A
    refine ⟨⟨inv, ?_, initial.hom_ext _ _⟩⟩
    ext x
    exact hV.elim x

/-- A morphism in `SimpleDirGraph` is a monomorphism iff its vertex map is injective. -/
theorem mono_iff_injective {G H : SimpleDirGraph.{u}} (f : G ⟶ H) :
    Mono f ↔ Function.Injective f.toV := by
  constructor
  · intro hf v₁ v₂ hv
    let g₁ : singleVertex ⟶ G := ⟨fun _ ↦ v₁, fun h ↦ False.elim h⟩
    let g₂ : singleVertex ⟶ G := ⟨fun _ ↦ v₂, fun h ↦ False.elim h⟩
    have hcomp : g₁ ≫ f = g₂ ≫ f := by
      ext _
      exact hv
    exact congrFun (congrArg Hom.toV ((cancel_mono f).mp hcomp)) PUnit.unit
  · intro hV
    refine ⟨fun {Z} g₁ g₂ hcomp ↦ ?_⟩
    ext x
    exact hV (congrFun (congrArg Hom.toV hcomp) x)

/-- Construct an isomorphism in `SimpleDirGraph` from a vertex equivalence preserving and
reflecting adjacency. -/
def isoOfEquiv {G H : SimpleDirGraph.{u}} (eV : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, G.graph.Adj u v ↔ H.graph.Adj (eV u) (eV v)) : G ≅ H where
  hom := ⟨eV, fun h ↦ (hadj _ _).mp h⟩
  inv := ⟨eV.symm, fun {u v} h ↦ by
    rw [hadj, eV.apply_symm_apply, eV.apply_symm_apply]
    exact h⟩
  hom_inv_id := by ext x; exact eV.symm_apply_apply x
  inv_hom_id := by ext x; exact eV.apply_symm_apply x

/-- A morphism in `SimpleDirGraph` is an isomorphism iff it is bijective on vertices and reflects
adjacency. -/
theorem isIso_iff {G H : SimpleDirGraph.{u}} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective f.toV ∧
      ∀ u v : G.V, G.graph.Adj u v ↔ H.graph.Adj (f.toV u) (f.toV v) := by
  constructor
  · intro hf
    let g : H ⟶ G := inv f
    have hfg : ∀ x, g.toV (f.toV x) = x := fun x ↦
      congrFun (congrArg Hom.toV (IsIso.hom_inv_id (f := f))) x
    have hgf : ∀ y, f.toV (g.toV y) = y := fun y ↦
      congrFun (congrArg Hom.toV (IsIso.inv_hom_id (f := f))) y
    refine ⟨⟨Function.LeftInverse.injective hfg, Function.RightInverse.surjective hgf⟩,
      fun u v ↦ ⟨f.map_adj, fun h ↦ ?_⟩⟩
    have h' := g.map_adj h
    rw [hfg, hfg] at h'
    exact h'
  · rintro ⟨hbi, hadj⟩
    exact ⟨⟨(isoOfEquiv (Equiv.ofBijective f.toV hbi) hadj).inv,
      by ext x; exact (Equiv.ofBijective f.toV hbi).symm_apply_apply x,
      by ext y; exact (Equiv.ofBijective f.toV hbi).apply_symm_apply y⟩⟩

/-- Canonical pullback object in `SimpleDirGraph`. -/
@[expose]
def pbObj {G₁ G₂ G₃ : SimpleDirGraph.{u}} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    SimpleDirGraph.{u} where
  V := { p : G₁.V × G₂.V // f.toV p.1 = g.toV p.2 }
  graph := ⟨fun p q ↦ G₁.graph.Adj p.1.1 q.1.1 ∧ G₂.graph.Adj p.1.2 q.1.2⟩

/-- First pullback projection in `SimpleDirGraph`. -/
@[expose]
def pbFst {G₁ G₂ G₃ : SimpleDirGraph.{u}} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    pbObj f g ⟶ G₁ :=
  ⟨fun p ↦ p.1.1, fun h ↦ h.1⟩

/-- Second pullback projection in `SimpleDirGraph`. -/
@[expose]
def pbSnd {G₁ G₂ G₃ : SimpleDirGraph.{u}} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    pbObj f g ⟶ G₂ :=
  ⟨fun p ↦ p.1.2, fun h ↦ h.2⟩

/-- The canonical pullback square in `SimpleDirGraph` is a categorical pullback. -/
theorem isPullback_pbObj {G₁ G₂ G₃ : SimpleDirGraph.{u}} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    IsPullback (pbFst f g) (pbSnd f g) f g := by
  rw [isPullback_iff_universal]
  refine ⟨by ext p; exact p.2, fun {W} h₁ h₂ hcomm ↦ ?_⟩
  let u : W ⟶ pbObj f g :=
    ⟨fun x ↦ ⟨(h₁.toV x, h₂.toV x), congrFun (congrArg Hom.toV hcomm) x⟩,
     fun hadj ↦ ⟨h₁.map_adj hadj, h₂.map_adj hadj⟩⟩
  refine ⟨u, ⟨by ext x; rfl, by ext x; rfl⟩, fun v ⟨hv₁, hv₂⟩ ↦ ?_⟩
  ext x
  exact Subtype.ext (Prod.ext (congrFun (congrArg Hom.toV hv₁) x)
    (congrFun (congrArg Hom.toV hv₂) x))

instance {G₁ G₂ G₃ : SimpleDirGraph.{u}} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    HasLimit (cospan f g) :=
  ⟨⟨_, (isPullback_pbObj f g).isLimit⟩⟩

instance : HasPullbacks SimpleDirGraph.{u} :=
  hasPullbacks_of_hasLimit_cospan SimpleDirGraph.{u}

/-- Characterization of pullbacks in `SimpleDirGraph`: a vertex pullback together with
conjunctive adjacency (`Adj u v ↔ Adj (fst u) (fst v) ∧ Adj (snd u) (snd v)`). -/
theorem isPullback_iff {P X Y Z : SimpleDirGraph.{u}}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g ↔
      IsPullback (TypeCat.ofHom fst.toV) (TypeCat.ofHom snd.toV)
        (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV) ∧
      ∀ u v : P.V, P.graph.Adj u v ↔
        X.graph.Adj (fst.toV u) (fst.toV v) ∧ Y.graph.Adj (snd.toV u) (snd.toV v) := by
  constructor
  · intro hpb
    have hcomm : fst ≫ f = snd ≫ g := hpb.w
    let e : P ≅ pbObj f g := hpb.isoPullback ≪≫ (isPullback_pbObj f g).isoPullback.symm
    have heFst : e.hom ≫ pbFst f g = fst := by
      simp only [e, Iso.trans_hom, Category.assoc, Iso.symm_hom,
        IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]
    have heSnd : e.hom ≫ pbSnd f g = snd := by
      simp only [e, Iso.trans_hom, Category.assoc, Iso.symm_hom,
        IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]
    obtain ⟨hVbi, hadj⟩ := (isIso_iff e.hom).mp inferInstance
    refine ⟨?_, fun u v ↦ ?_⟩
    · rw [Types.isPullback_iff]
      refine ⟨by ext x; exact congrFun (congrArg Hom.toV hcomm) x, fun p₁ p₂ ⟨h₁, h₂⟩ ↦ ?_,
        fun x y hxy ↦ ?_⟩
      · apply hVbi.1
        apply Subtype.ext
        have hf1 : (e.hom.toV p₁).1.1 = fst.toV p₁ := congrFun (congrArg Hom.toV heFst) p₁
        have hf2 : (e.hom.toV p₂).1.1 = fst.toV p₂ := congrFun (congrArg Hom.toV heFst) p₂
        have hs1 : (e.hom.toV p₁).1.2 = snd.toV p₁ := congrFun (congrArg Hom.toV heSnd) p₁
        have hs2 : (e.hom.toV p₂).1.2 = snd.toV p₂ := congrFun (congrArg Hom.toV heSnd) p₂
        exact Prod.ext (hf1.trans (h₁.trans hf2.symm)) (hs1.trans (h₂.trans hs2.symm))
      · obtain ⟨p, hp⟩ := hVbi.2 ⟨(x, y), hxy⟩
        refine ⟨p, ?_, ?_⟩
        · have h1 := congrFun (congrArg Hom.toV heFst) p
          simpa only [TypeCat.ofHom_apply, comp_toV, Function.comp_apply, hp, pbFst] using h1.symm
        · have h2 := congrFun (congrArg Hom.toV heSnd) p
          simpa only [TypeCat.ofHom_apply, comp_toV, Function.comp_apply, hp, pbSnd] using h2.symm
    · have h1 := hadj u v
      have hf1 : (e.hom.toV u).1.1 = fst.toV u := congrFun (congrArg Hom.toV heFst) u
      have hf2 : (e.hom.toV v).1.1 = fst.toV v := congrFun (congrArg Hom.toV heFst) v
      have hs1 : (e.hom.toV u).1.2 = snd.toV u := congrFun (congrArg Hom.toV heSnd) u
      have hs2 : (e.hom.toV v).1.2 = snd.toV v := congrFun (congrArg Hom.toV heSnd) v
      simpa only [pbObj, hf1, hf2, hs1, hs2] using h1
  · rintro ⟨hV, hadj⟩
    rw [isPullback_iff_universal]
    rw [isPullback_iff_universal] at hV
    refine ⟨by ext x; exact ConcreteCategory.congr_hom hV.1 x, fun {W} c₁ c₂ hc ↦ ?_⟩
    have hcV : TypeCat.ofHom c₁.toV ≫ TypeCat.ofHom f.toV =
        TypeCat.ofHom c₂.toV ≫ TypeCat.ofHom g.toV := by
      ext x
      exact congrFun (congrArg Hom.toV hc) x
    obtain ⟨uV, ⟨hu₁, hu₂⟩, huuniq⟩ := hV.2 (TypeCat.ofHom c₁.toV) (TypeCat.ofHom c₂.toV) hcV
    let u : W ⟶ P :=
      ⟨fun x ↦ uV x, fun {a b} hab ↦ (hadj _ _).mpr
        ⟨by
          have h1a : fst.toV (uV a) = c₁.toV a := ConcreteCategory.congr_hom hu₁ a
          have h1b : fst.toV (uV b) = c₁.toV b := ConcreteCategory.congr_hom hu₁ b
          rw [h1a, h1b]; exact c₁.map_adj hab,
         by
          have h2a : snd.toV (uV a) = c₂.toV a := ConcreteCategory.congr_hom hu₂ a
          have h2b : snd.toV (uV b) = c₂.toV b := ConcreteCategory.congr_hom hu₂ b
          rw [h2a, h2b]; exact c₂.map_adj hab⟩⟩
    refine ⟨u, ⟨by ext x; exact ConcreteCategory.congr_hom hu₁ x,
      by ext x; exact ConcreteCategory.congr_hom hu₂ x⟩, fun v ⟨hv₁, hv₂⟩ ↦ ?_⟩
    have hvV : TypeCat.ofHom v.toV = uV := huuniq (TypeCat.ofHom v.toV)
      ⟨by ext x; exact congrFun (congrArg Hom.toV hv₁) x,
       by ext x; exact congrFun (congrArg Hom.toV hv₂) x⟩
    ext x
    exact ConcreteCategory.congr_hom hvV x

/-- Characterization of pushouts in `SimpleDirGraph`: a vertex pushout together with induced
adjacency (`P.Adj u v` iff it is the image of an edge in `X` or `Y`). -/
theorem isPushout_iff {Z X Y P : SimpleDirGraph.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    IsPushout f g inl inr ↔
      IsPushout (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
        (TypeCat.ofHom inl.toV) (TypeCat.ofHom inr.toV) ∧
      ∀ u v : P.V, P.graph.Adj u v ↔
        (∃ a b : X.V, X.graph.Adj a b ∧ inl.toV a = u ∧ inl.toV b = v) ∨
        (∃ a b : Y.V, Y.graph.Adj a b ∧ inr.toV a = u ∧ inr.toV b = v) := by
  constructor
  · intro hpo
    rw [isPushout_iff_universal] at hpo
    have hV : IsPushout (TypeCat.ofHom f.toV) (TypeCat.ofHom g.toV)
        (TypeCat.ofHom inl.toV) (TypeCat.ofHom inr.toV) := by
      rw [isPushout_iff_universal]
      refine ⟨by ext z; exact congrFun (congrArg Hom.toV hpo.1) z, fun {W} c₁ c₂ hc ↦ ?_⟩
      let Wtop : SimpleDirGraph.{u} := ⟨W, ⊤⟩
      let c₁G : X ⟶ Wtop := ⟨fun x ↦ c₁ x, fun _ ↦ trivial⟩
      let c₂G : Y ⟶ Wtop := ⟨fun y ↦ c₂ y, fun _ ↦ trivial⟩
      have hcG : f ≫ c₁G = g ≫ c₂G := by
        ext z
        exact ConcreteCategory.congr_hom hc z
      obtain ⟨d, ⟨hd₁, hd₂⟩, hduniq⟩ := hpo.2 c₁G c₂G hcG
      refine ⟨TypeCat.ofHom d.toV,
        ⟨by ext x; exact congrFun (congrArg Hom.toV hd₁) x,
         by ext y; exact congrFun (congrArg Hom.toV hd₂) y⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
      let yG : P ⟶ Wtop := ⟨fun p ↦ y p, fun _ ↦ trivial⟩
      have hyG := hduniq yG
        ⟨by ext x; exact ConcreteCategory.congr_hom hy₁ x,
         by ext x; exact ConcreteCategory.congr_hom hy₂ x⟩
      ext p
      exact congrFun (congrArg Hom.toV hyG) p
    refine ⟨hV, fun u v ↦ ⟨fun hadj ↦ ?_, ?_⟩⟩
    · let Pmin : SimpleDirGraph.{u} :=
        { V := P.V
          graph := ⟨fun u v ↦
            (∃ a b : X.V, X.graph.Adj a b ∧ inl.toV a = u ∧ inl.toV b = v) ∨
            (∃ a b : Y.V, Y.graph.Adj a b ∧ inr.toV a = u ∧ inr.toV b = v)⟩ }
      let inl' : X ⟶ Pmin := ⟨inl.toV, fun h ↦ Or.inl ⟨_, _, h, rfl, rfl⟩⟩
      let inr' : Y ⟶ Pmin := ⟨inr.toV, fun h ↦ Or.inr ⟨_, _, h, rfl, rfl⟩⟩
      have hcomm' : f ≫ inl' = g ≫ inr' := by
        ext z
        exact congrFun (congrArg Hom.toV hpo.1) z
      obtain ⟨d, ⟨hd₁, hd₂⟩, _⟩ := hpo.2 inl' inr' hcomm'
      have hdV : d.toV = id := by
        rw [isPushout_iff_universal] at hV
        obtain ⟨_, _, huniq⟩ := hV.2 (TypeCat.ofHom inl.toV) (TypeCat.ofHom inr.toV)
          (by ext z; exact congrFun (congrArg Hom.toV hpo.1) z)
        have h1 := huniq (TypeCat.ofHom d.toV)
          ⟨by ext x; exact congrFun (congrArg Hom.toV hd₁) x,
           by ext y; exact congrFun (congrArg Hom.toV hd₂) y⟩
        have h2 := huniq (𝟙 P.V) ⟨by ext x; rfl, by ext y; rfl⟩
        funext p
        exact ConcreteCategory.congr_hom (h1.trans h2.symm) p
      have h' := d.map_adj hadj
      rw [hdV] at h'
      exact h'
    · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
      · exact inl.map_adj hab
      · exact inr.map_adj hab
  · rintro ⟨hV, hadj⟩
    rw [isPushout_iff_universal]
    rw [isPushout_iff_universal] at hV
    refine ⟨by ext z; exact ConcreteCategory.congr_hom hV.1 z, fun {W} c₁ c₂ hc ↦ ?_⟩
    have hcV : TypeCat.ofHom f.toV ≫ TypeCat.ofHom c₁.toV =
        TypeCat.ofHom g.toV ≫ TypeCat.ofHom c₂.toV := by
      ext z
      exact congrFun (congrArg Hom.toV hc) z
    obtain ⟨dV, ⟨hd₁, hd₂⟩, hduniq⟩ := hV.2 (TypeCat.ofHom c₁.toV) (TypeCat.ofHom c₂.toV) hcV
    let d : P ⟶ W :=
      ⟨fun p ↦ dV p, fun {u v} huv ↦ by
        rcases (hadj u v).mp huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
        · have h1a : dV (inl.toV a) = c₁.toV a := ConcreteCategory.congr_hom hd₁ a
          have h1b : dV (inl.toV b) = c₁.toV b := ConcreteCategory.congr_hom hd₁ b
          rw [h1a, h1b]
          exact c₁.map_adj hab
        · have h2a : dV (inr.toV a) = c₂.toV a := ConcreteCategory.congr_hom hd₂ a
          have h2b : dV (inr.toV b) = c₂.toV b := ConcreteCategory.congr_hom hd₂ b
          rw [h2a, h2b]
          exact c₂.map_adj hab⟩
    refine ⟨d, ⟨by ext x; exact ConcreteCategory.congr_hom hd₁ x,
      by ext y; exact ConcreteCategory.congr_hom hd₂ y⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    have hyV : TypeCat.ofHom y.toV = dV := hduniq (TypeCat.ofHom y.toV)
      ⟨by ext x; exact congrFun (congrArg Hom.toV hy₁) x,
       by ext x; exact congrFun (congrArg Hom.toV hy₂) x⟩
    ext p
    exact ConcreteCategory.congr_hom hyV p

end SimpleDirGraph

end SimpleDirGraphCategory

section Caveat2SimpleDirGraph

/-- Section 3, Caveat 2: in `SimpleDirGraph`, even when `l : K ⟶ L` and `m : L ⟶ G` are both
monomorphisms, a pushout complement need not be unique up to isomorphism (`twoDiscrete` and
`singleEdge` are both pushout complements for `twoDiscrete ↣ singleEdge` at `m = 𝟙 singleEdge`). -/
theorem non_unique_pushoutComplement_simpleDirGraph_mono :
    let l : SimpleDirGraph.twoDiscrete.{u} ⟶ SimpleDirGraph.singleEdge.{u} :=
      ⟨id, fun h ↦ False.elim h⟩
    let m : SimpleDirGraph.singleEdge.{u} ⟶ SimpleDirGraph.singleEdge.{u} := 𝟙 _
    Mono l ∧ Mono m ∧
    ∃ (k₁ : SimpleDirGraph.twoDiscrete.{u} ⟶ SimpleDirGraph.twoDiscrete.{u})
      (g₁ : SimpleDirGraph.twoDiscrete.{u} ⟶ SimpleDirGraph.singleEdge.{u})
      (k₂ : SimpleDirGraph.twoDiscrete.{u} ⟶ SimpleDirGraph.singleEdge.{u})
      (g₂ : SimpleDirGraph.singleEdge.{u} ⟶ SimpleDirGraph.singleEdge.{u}),
      IsPushoutComplement l m k₁ g₁ ∧
      IsPushoutComplement l m k₂ g₂ ∧
      IsEmpty (SimpleDirGraph.twoDiscrete.{u} ≅ SimpleDirGraph.singleEdge.{u}) := by
  intro l m
  have hl_mono : Mono l := (SimpleDirGraph.mono_iff_injective l).mpr Function.injective_id
  have hm_mono : Mono m := inferInstance
  refine ⟨hl_mono, hm_mono, 𝟙 _, l, l, 𝟙 _, ?_, ?_, ?_⟩
  · rw [isPushoutComplement_iff, SimpleDirGraph.isPushout_iff]
    refine ⟨?_, fun u v ↦ ?_⟩
    · change IsPushout (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      exact IsPushout.of_horiz_isIso ⟨by simp⟩
    · constructor
      · intro huv
        exact Or.inl ⟨u, v, huv, rfl, rfl⟩
      · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, _, _⟩)
        · exact hab
        · exact False.elim hab
  · rw [isPushoutComplement_iff, SimpleDirGraph.isPushout_iff]
    refine ⟨?_, fun u v ↦ ?_⟩
    · change IsPushout (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      exact IsPushout.of_horiz_isIso ⟨by simp⟩
    · constructor
      · intro huv
        exact Or.inl ⟨u, v, huv, rfl, rfl⟩
      · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩) <;> exact hab
  · refine ⟨fun e ↦ ?_⟩
    have h01 : SimpleDirGraph.singleEdge.{u}.graph.Adj (ULift.up 0) (ULift.up 1) := ⟨rfl, rfl⟩
    exact e.inv.map_adj h01

end Caveat2SimpleDirGraph

section SetDPUExample

/-- Section 6 (`Set` example): a double pullback rewrite step in `Type u` that replaces a
3-element pattern subset by a 2-element pattern subset while preserving a 2-element context
(`|G| = 5` rewritten to `|H| = 4` via `|D| = 3`). -/
theorem dpu_set_three_to_two :
    let A : Type u := ULift Bool
    let L : Type u := ULift (Fin 4)
    let R : Type u := ULift (Fin 3)
    let G : Type u := ULift (Fin 5)
    let H : Type u := ULift (Fin 4)
    let l : L ⟶ A := TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 3)
    let r : R ⟶ A := TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 2)
    let m : G ⟶ L := TypeCat.ofHom fun x ↦
      ULift.up (if h : x.down.val < 3 then ⟨x.down.val, by omega⟩ else 3)
    let ρ : DPURule (Type u) := ⟨L, A, R, l, r⟩
    DPUStep ρ m H := by
  intro A L R G H l r m ρ
  let D : Type u := ULift (Fin 3)
  let q : G ⟶ D := TypeCat.ofHom fun x ↦
    ULift.up (if x.down.val < 3 then 0 else if x.down.val = 3 then 1 else 2)
  let u : D ⟶ A := TypeCat.ofHom fun x ↦ ULift.up (x.down.val != 0)
  let hD : H ⟶ D := TypeCat.ofHom fun x ↦
    ULift.up (if x.down.val < 2 then 0 else if x.down.val = 2 then 1 else 2)
  let hR : H ⟶ R := TypeCat.ofHom fun x ↦
    ULift.up (if h : x.down.val < 2 then ⟨x.down.val, by omega⟩ else 2)
  rw [dpuStep_iff]
  refine ⟨D, q, u, hD, hR, ?_, ?_⟩
  · rw [isPullbackComplement_iff, Types.isPullback_iff]
    refine ⟨by
        ext ⟨⟨i, hi⟩⟩
        interval_cases i <;> rfl,
      fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ ⟨h₁, h₂⟩ ↦ by
        have h1 : (m ⟨⟨i, hi⟩⟩).down.val = (m ⟨⟨j, hj⟩⟩).down.val :=
          congrArg (fun x : ULift (Fin 4) ↦ x.down.val) h₁
        have h2 : (q ⟨⟨i, hi⟩⟩).down.val = (q ⟨⟨j, hj⟩⟩).down.val :=
          congrArg (fun x : ULift (Fin 3) ↦ x.down.val) h₂
        interval_cases i <;> interval_cases j <;> simp [q, m] at h1 h2 ⊢,
      fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ hij ↦ by
        have h := congrArg ULift.down hij
        interval_cases i <;> interval_cases j <;> simp [ρ, u, l] at h
        · exact ⟨ULift.up 0, rfl, rfl⟩
        · exact ⟨ULift.up 1, rfl, rfl⟩
        · exact ⟨ULift.up 2, rfl, rfl⟩
        · exact ⟨ULift.up 3, rfl, rfl⟩
        · exact ⟨ULift.up 4, rfl, rfl⟩⟩
  · rw [Types.isPullback_iff]
    refine ⟨by
        ext ⟨⟨i, hi⟩⟩
        interval_cases i <;> rfl,
      fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ ⟨h₁, h₂⟩ ↦ by
        have h1 : (hD ⟨⟨i, hi⟩⟩).down.val = (hD ⟨⟨j, hj⟩⟩).down.val :=
          congrArg (fun x : ULift (Fin 3) ↦ x.down.val) h₁
        have h2 : (hR ⟨⟨i, hi⟩⟩).down.val = (hR ⟨⟨j, hj⟩⟩).down.val :=
          congrArg (fun x : ULift (Fin 3) ↦ x.down.val) h₂
        interval_cases i <;> interval_cases j <;> simp [hD, hR] at h1 h2 ⊢,
      fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ hij ↦ by
        have h := congrArg ULift.down hij
        interval_cases i <;> interval_cases j <;> simp [ρ, u, r] at h
        · exact ⟨ULift.up 0, rfl, rfl⟩
        · exact ⟨ULift.up 1, rfl, rfl⟩
        · exact ⟨ULift.up 2, rfl, rfl⟩
        · exact ⟨ULift.up 3, rfl, rfl⟩⟩

end SetDPUExample

section BauderonDPU

/-- Bauderon's alphabet graph `A` (`[3, Definition 6]`, Section 6): complete reflexive directed
graph on `{-1} ∪ ℕ` (`none` encodes pattern sink `-1`, `some 0` encodes context sink `0`, and
`some (n + 1)` encodes interface item `n + 1`) with the edges between `-1` and `0` removed. -/
@[expose]
def bauderonAlphabet : SimpleDirGraph.{u} where
  V := ULift (Option ℕ)
  graph := ⟨fun x y ↦
    ¬ ((x.down = none ∧ y.down = some 0) ∨ (x.down = some 0 ∧ y.down = none))⟩

/-- Bauderon's VR-rule condition (`[3, Definition 8]`, Section 6): a morphism `x : X ⟶ A` into
the alphabet graph such that `|x⁻¹(0)| = 1` and `|x⁻¹(n + 1)| ≤ 1` for every `n : ℕ`. -/
def IsVRRule {X : SimpleDirGraph.{u}} (x : X ⟶ bauderonAlphabet.{u}) : Prop :=
  (∃! v : X.V, x.toV v = ULift.up (some 0)) ∧
  ∀ n : ℕ, ∀ v₁ v₂ : X.V,
    x.toV v₁ = ULift.up (some (n + 1)) → x.toV v₂ = ULift.up (some (n + 1)) → v₁ = v₂

/-- The monomorphism `p : 1 ↣ A` selecting the pattern sink `-1` (`none`) and its self-loop in
Bauderon's alphabet graph `A`. -/
@[expose]
def bauderonPatternSink : SimpleDirGraph.terminalObj.{u} ⟶ bauderonAlphabet.{u} where
  toV _ := ULift.up none
  map_adj _ := by simp [bauderonAlphabet]

/-- Bauderon's constrained occurrence condition (`[3, Definition 15]`, Section 6): `m : G ⟶ L`
maps a unique subgraph `P ↣ G` isomorphically onto the designated pattern `P = l⁻¹(-1)` of `L`
(two pasted pullback squares along `bauderonPatternSink : 1 ↣ A`). -/
def IsBauderonOccurrence {L G : SimpleDirGraph.{u}}
    (l : L ⟶ bauderonAlphabet.{u}) (m : G ⟶ L) : Prop :=
  ∃ (P : SimpleDirGraph.{u}) (p' : P ⟶ G) (pL : P ⟶ L)
    (t : P ⟶ SimpleDirGraph.terminalObj.{u}),
    Mono p' ∧
    IsPullback pL t l bauderonPatternSink ∧
    IsPullback (𝟙 P) p' pL m

/-- Left-hand side `L` of the Section 6 Observation 1 loop-addition DPU rule: pattern node `0`
(no loop, mapped to `-1`) and context sink `1` (with loop, mapped to `0`). -/
@[expose]
def bauderonLoopL : SimpleDirGraph.{u} where
  V := ULift (Fin 2)
  graph := ⟨fun x y ↦ x.down = 1 ∧ y.down = 1⟩

/-- Right-hand side `R` of the Section 6 Observation 1 loop-addition DPU rule: pattern node `0`
(with loop, mapped to `-1`) and context sink `1` (with loop, mapped to `0`). -/
@[expose]
def bauderonLoopR : SimpleDirGraph.{u} where
  V := ULift (Fin 2)
  graph := ⟨fun x y ↦ x.down = y.down⟩

/-- Left VR-rule leg `l : bauderonLoopL ⟶ bauderonAlphabet`. -/
@[expose]
def bauderonLoopLMor : bauderonLoopL.{u} ⟶ bauderonAlphabet.{u} where
  toV v := if v.down = 0 then ULift.up none else ULift.up (some 0)
  map_adj {x y} h := by
    rcases h with ⟨hx, hy⟩
    simp [bauderonAlphabet, hx, hy]

/-- Right VR-rule leg `r : bauderonLoopR ⟶ bauderonAlphabet`. -/
@[expose]
def bauderonLoopRMor : bauderonLoopR.{u} ⟶ bauderonAlphabet.{u} where
  toV v := if v.down = 0 then ULift.up none else ULift.up (some 0)
  map_adj {x y} h := by
    have hxy : x.down = y.down := h
    rw [hxy]
    by_cases hy : y.down = 0 <;> simp [bauderonAlphabet, hy]

/-- Section 6, Observation 1: the double pullback rule `L ⟶ A ⟵ R` specifying the addition of a
loop to a singleton component. -/
@[expose]
def bauderonAddLoopRule : DPURule SimpleDirGraph.{u} where
  lhs := bauderonLoopL
  mid := bauderonAlphabet
  rhs := bauderonLoopR
  left := bauderonLoopLMor
  right := bauderonLoopRMor

/-- Section 6, Observation 1: Bauderon's DPU formalism (`[3]`) is nondeterministic even on a
valid VR-rule (`bauderonAddLoopRule`) and constrained occurrence (`m : singleVertex ⟶ L`): two
distinct pullback complements exist (`D₁ = singleVertex` without loop and `D₂ = terminalObj`
with loop), yielding non-isomorphic rewrite results `H₁ = singleVertex` (identity step) and
`H₂ = terminalObj` (loop added). -/
theorem bauderon_dpu_nondeterministic :
    let m : SimpleDirGraph.singleVertex.{u} ⟶ bauderonAddLoopRule.{u}.lhs :=
      ⟨fun _ ↦ ULift.up 0, fun h ↦ False.elim h⟩
    IsVRRule bauderonAddLoopRule.{u}.left ∧
    IsVRRule bauderonAddLoopRule.{u}.right ∧
    IsBauderonOccurrence bauderonAddLoopRule.{u}.left m ∧
    DPUStep bauderonAddLoopRule.{u} m SimpleDirGraph.singleVertex.{u} ∧
    DPUStep bauderonAddLoopRule.{u} m SimpleDirGraph.terminalObj.{u} ∧
    IsEmpty (SimpleDirGraph.singleVertex.{u} ≅ SimpleDirGraph.terminalObj.{u}) := by
  intro m
  have hvrL : IsVRRule bauderonAddLoopRule.{u}.left := by
    refine ⟨⟨ULift.up 1, rfl, fun ⟨⟨i, hi⟩⟩ h ↦ ?_⟩, fun n ⟨⟨i, hi⟩⟩ _ h _ ↦ ?_⟩
    · interval_cases i
      · have h' : (none : Option ℕ) = some 0 :=
          congrArg (fun a : ULift (Option ℕ) ↦ a.down) h
        cases h'
      · rfl
    · interval_cases i
      · have h' : (none : Option ℕ) = some (n + 1) :=
          congrArg (fun a : ULift (Option ℕ) ↦ a.down) h
        cases h'
      · have h0 : (0 : ℕ) = n + 1 :=
          Option.some.inj (congrArg (fun a : ULift (Option ℕ) ↦ a.down) h)
        omega
  have hvrR : IsVRRule bauderonAddLoopRule.{u}.right := by
    refine ⟨⟨ULift.up 1, rfl, fun ⟨⟨i, hi⟩⟩ h ↦ ?_⟩, fun n ⟨⟨i, hi⟩⟩ _ h _ ↦ ?_⟩
    · interval_cases i
      · have h' : (none : Option ℕ) = some 0 :=
          congrArg (fun a : ULift (Option ℕ) ↦ a.down) h
        cases h'
      · rfl
    · interval_cases i
      · have h' : (none : Option ℕ) = some (n + 1) :=
          congrArg (fun a : ULift (Option ℕ) ↦ a.down) h
        cases h'
      · have h0 : (0 : ℕ) = n + 1 :=
          Option.some.inj (congrArg (fun a : ULift (Option ℕ) ↦ a.down) h)
        omega
  have hocc : IsBauderonOccurrence bauderonAddLoopRule.{u}.left m := by
    let t : SimpleDirGraph.singleVertex.{u} ⟶ SimpleDirGraph.terminalObj.{u} :=
      ⟨fun _ ↦ PUnit.unit, fun _ ↦ trivial⟩
    refine ⟨SimpleDirGraph.singleVertex.{u}, 𝟙 _, m, t, inferInstance, ?_, ?_⟩
    · refine (SimpleDirGraph.isPullback_iff m t bauderonLoopLMor bauderonPatternSink).mpr ⟨?_,
        fun _ _ ↦ ⟨fun h ↦ False.elim h, fun h ↦ by cases h.1.1⟩⟩
      rw [Types.isPullback_iff]
      refine ⟨by ext _; rfl, fun _ _ _ ↦ rfl, fun ⟨⟨i, hi⟩⟩ _ h ↦ ?_⟩
      interval_cases i
      · exact ⟨PUnit.unit, rfl, rfl⟩
      · have h' := congrArg (fun a : ULift (Option ℕ) ↦ a.down) h; cases h'
    · refine (SimpleDirGraph.isPullback_iff (𝟙 _) (𝟙 _) m m).mpr
        ⟨?_, fun _ _ ↦ ⟨fun h ↦ False.elim h, fun h ↦ False.elim h.1⟩⟩
      rw [Types.isPullback_iff]
      exact ⟨by ext _; rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨PUnit.unit, rfl, rfl⟩⟩
  have hstep₁ : DPUStep bauderonAddLoopRule.{u} m SimpleDirGraph.singleVertex.{u} := by
    rw [dpuStep_iff]
    let u₁ : SimpleDirGraph.singleVertex.{u} ⟶ bauderonAlphabet.{u} :=
      ⟨fun _ ↦ ULift.up none, fun h ↦ False.elim h⟩
    let hR₁ : SimpleDirGraph.singleVertex.{u} ⟶ bauderonLoopR.{u} :=
      ⟨fun _ ↦ ULift.up 0, fun h ↦ False.elim h⟩
    refine ⟨SimpleDirGraph.singleVertex.{u}, 𝟙 _, u₁, 𝟙 _, hR₁, ?_, ?_⟩
    · refine (isPullbackComplement_iff m bauderonLoopLMor (𝟙 _) u₁).mpr
        ((SimpleDirGraph.isPullback_iff m (𝟙 _) bauderonLoopLMor u₁).mpr
          ⟨?_, fun _ _ ↦ ⟨fun h ↦ False.elim h, fun h ↦ False.elim h.2⟩⟩)
      rw [Types.isPullback_iff]
      refine ⟨by ext _; rfl, fun _ _ _ ↦ rfl, fun ⟨⟨i, hi⟩⟩ _ h ↦ ?_⟩
      interval_cases i
      · exact ⟨PUnit.unit, rfl, rfl⟩
      · have h' := congrArg (fun a : ULift (Option ℕ) ↦ a.down) h; cases h'
    · refine (SimpleDirGraph.isPullback_iff (𝟙 _) hR₁ u₁ bauderonLoopRMor).mpr
        ⟨?_, fun _ _ ↦ ⟨fun h ↦ False.elim h, fun h ↦ False.elim h.1⟩⟩
      rw [Types.isPullback_iff]
      refine ⟨by ext _; rfl, fun _ _ _ ↦ rfl, fun _ ⟨⟨i, hi⟩⟩ h ↦ ?_⟩
      interval_cases i
      · exact ⟨PUnit.unit, rfl, rfl⟩
      · have h' := congrArg (fun a : ULift (Option ℕ) ↦ a.down) h; cases h'
  have hstep₂ : DPUStep bauderonAddLoopRule.{u} m SimpleDirGraph.terminalObj.{u} := by
    rw [dpuStep_iff]
    let q₂ : SimpleDirGraph.singleVertex.{u} ⟶ SimpleDirGraph.terminalObj.{u} :=
      ⟨fun _ ↦ PUnit.unit, fun h ↦ False.elim h⟩
    let hR₂ : SimpleDirGraph.terminalObj.{u} ⟶ bauderonLoopR.{u} :=
      ⟨fun _ ↦ ULift.up 0, fun _ ↦ rfl⟩
    refine ⟨SimpleDirGraph.terminalObj.{u}, q₂, bauderonPatternSink, 𝟙 _, hR₂, ?_, ?_⟩
    · refine (isPullbackComplement_iff m bauderonLoopLMor q₂ bauderonPatternSink).mpr
        ((SimpleDirGraph.isPullback_iff m q₂ bauderonLoopLMor bauderonPatternSink).mpr
          ⟨?_, fun _ _ ↦ ⟨fun h ↦ False.elim h, fun h ↦ by cases h.1.1⟩⟩)
      rw [Types.isPullback_iff]
      refine ⟨by ext _; rfl, fun _ _ _ ↦ rfl, fun ⟨⟨i, hi⟩⟩ _ h ↦ ?_⟩
      interval_cases i
      · exact ⟨PUnit.unit, rfl, rfl⟩
      · have h' := congrArg (fun a : ULift (Option ℕ) ↦ a.down) h; cases h'
    · refine (SimpleDirGraph.isPullback_iff (𝟙 _) hR₂ bauderonPatternSink bauderonLoopRMor).mpr
        ⟨?_, fun _ _ ↦ ⟨fun _ ↦ ⟨trivial, rfl⟩, fun _ ↦ trivial⟩⟩
      rw [Types.isPullback_iff]
      refine ⟨by ext _; rfl, fun _ _ _ ↦ rfl, fun _ ⟨⟨i, hi⟩⟩ h ↦ ?_⟩
      interval_cases i
      · exact ⟨PUnit.unit, rfl, rfl⟩
      · have h' := congrArg (fun a : ULift (Option ℕ) ↦ a.down) h; cases h'
  refine ⟨hvrL, hvrR, hocc, hstep₁, hstep₂, ⟨fun e ↦ ?_⟩⟩
  exact e.inv.map_adj (show SimpleDirGraph.terminalObj.{u}.graph.Adj PUnit.unit PUnit.unit from
    trivial)

/-- Context-typed `PBPO+` rule in `SimpleDirGraph` implementing deterministic loop addition on an
isolated singleton component (Section 6, Observation 1 contrast): `L = K = singleVertex`,
`R = terminalObj`, and `L' = K' = bauderonLoopL` (forbidding edges to/from the isolated pattern
node `0`). -/
@[expose]
def pbpoAddLoopRule : PBPORule SimpleDirGraph.{u} where
  L := SimpleDirGraph.singleVertex
  L' := bauderonLoopL
  K := SimpleDirGraph.singleVertex
  K' := bauderonLoopL
  R := SimpleDirGraph.terminalObj
  l := 𝟙 _
  r := ⟨fun _ ↦ PUnit.unit, fun h ↦ False.elim h⟩
  tL := ⟨fun _ ↦ ULift.up 0, fun h ↦ False.elim h⟩
  tK := ⟨fun _ ↦ ULift.up 0, fun h ↦ False.elim h⟩
  l' := 𝟙 _
  isPullback := IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp, Category.comp_id]⟩

/-- Section 6, Observation 1 contrast: `pbpoAddLoopRule` rewrites `singleVertex` deterministically
to `terminalObj` (every `PBPO+` step at the match yields a graph isomorphic to `terminalObj`). -/
theorem pbpo_add_loop_deterministic :
    let m : pbpoAddLoopRule.{u}.L ⟶ SimpleDirGraph.singleVertex.{u} := 𝟙 _
    let α : SimpleDirGraph.singleVertex.{u} ⟶ pbpoAddLoopRule.{u}.L' := pbpoAddLoopRule.{u}.tL
    PBPOStep pbpoAddLoopRule.{u} m α SimpleDirGraph.terminalObj.{u} ∧
    ∀ H : SimpleDirGraph.{u},
      PBPOStep pbpoAddLoopRule.{u} m α H → Nonempty (H ≅ SimpleDirGraph.terminalObj.{u}) := by
  intro m α
  let rMor : SimpleDirGraph.singleVertex.{u} ⟶ SimpleDirGraph.terminalObj.{u} :=
    ⟨fun _ ↦ PUnit.unit, fun h ↦ False.elim h⟩
  let tMor : SimpleDirGraph.singleVertex.{u} ⟶ bauderonLoopL.{u} :=
    ⟨fun _ ↦ ULift.up 0, fun h ↦ False.elim h⟩
  have hsm : IsStrongMatch pbpoAddLoopRule.{u}.tL m α := by
    refine (isStrongMatch_iff tMor (𝟙 _) tMor).mpr
      ((SimpleDirGraph.isPullback_iff (𝟙 _) (𝟙 _) tMor tMor).mpr
        ⟨?_, fun _ _ ↦ ⟨fun h ↦ False.elim h, fun h ↦ False.elim h.1⟩⟩)
    rw [Types.isPullback_iff]
    exact ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨PUnit.unit, rfl, rfl⟩⟩
  have hstep : PBPOStep pbpoAddLoopRule.{u} m α SimpleDirGraph.terminalObj.{u} := by
    rw [pbpoStep_iff]
    refine ⟨hsm, SimpleDirGraph.singleVertex.{u}, 𝟙 _, tMor, 𝟙 _, rMor, 𝟙 _,
      ?_, by simp only [Category.id_comp, pbpoAddLoopRule, tMor], ?_⟩
    · exact IsPullback.of_horiz_isIso (fst := 𝟙 SimpleDirGraph.singleVertex.{u}) (snd := tMor)
        (f := tMor) (g := 𝟙 bauderonLoopL.{u}) ⟨by simp only [Category.id_comp, Category.comp_id]⟩
    · refine (SimpleDirGraph.isPushout_iff (𝟙 SimpleDirGraph.singleVertex.{u}) rMor rMor
        (𝟙 SimpleDirGraph.terminalObj.{u})).mpr ⟨?_, fun _ _ ↦ ?_⟩
      · change IsPushout (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
        exact IsPushout.of_horiz_isIso ⟨by simp⟩
      · exact ⟨fun _ ↦ Or.inr ⟨PUnit.unit, PUnit.unit, trivial, rfl, rfl⟩, fun _ ↦ trivial⟩
  exact ⟨hstep, fun H hH ↦ pbpoStep_unique_iso hH hstep⟩

end BauderonDPU

section BauderonJacquetRemarks

/-- Section 6 (Bauderon & Jacquet `[4]`): the slice category `SimpleDirGraph / 1` over the
terminal graph `1` is equivalent to `SimpleDirGraph` (reusing Mathlib's
`CategoryTheory.Over.equivalenceOfIsTerminal`). -/
noncomputable def simpleDirGraph_over_terminal_equiv :
    Over (terminal SimpleDirGraph.{u}) ≌ SimpleDirGraph.{u} :=
  Over.equivalenceOfIsTerminal terminalIsTerminal

/-- Section 6 (Bauderon & Jacquet `[4]`): because `SimpleDirGraph` has strict initial objects,
under unconstrained pullback-complement occurrences every `DPURule` rewrites the initial (empty)
graph to itself. -/
theorem dpuStep_simpleDirGraph_initial_self (ρ : DPURule SimpleDirGraph.{u}) :
    DPUStep ρ (initial.to ρ.lhs) (⊥_ SimpleDirGraph.{u}) := by
  obtain ⟨m, hm⟩ := dpuStep_strictInitial_self (initialIsInitial (C := SimpleDirGraph.{u})) ρ
  exact (initial.hom_ext m (initial.to ρ.lhs)) ▸ hm

end BauderonJacquetRemarks

end Papers.arxiv_2301_12912
