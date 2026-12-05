module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eytan Singher, Shachar Itzhaky, "Colored
   E-Graph: Equality Reasoning with Conditions", arXiv:2305.19203,
   https://arxiv.org/abs/2305.19203. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19203.EGraph

/-!
# Colored E-Graphs, Clone Semantics, and Monochrome Insertion Soundness

This module formalizes Section 3 (*Colored E-Graphs: Overall Design*) of Eytan Singher and
Shachar Itzhaky, *Colored E-Graph: Equality Reasoning with Conditions* (`arXiv:2305.19203`,
`main.tex`, lines 338–552).

## Main definitions

* `Papers.arxiv_2305_19203.CloneFamily`: reference *clone semantics* (`main.tex:443-453`)
  consisting of a base (black) e-graph and one separate coarsened e-graph per color `c : C`,
  with operations `blackUnion`, `coloredUnion`, `rebuildAll`, `addFreshENode`, and `ematchColor`.
* `Papers.arxiv_2305_19203.RepPartition` and `coarseningEquivRepPartition`: multi-level
  union-find correspondence (`main.tex:493-497`) identifying coarsenings of `black : Partition n`
  bijectively with smaller partitions over the canonical representatives of `black`.
* `Papers.arxiv_2305_19203.ColoredEGraph`: basic colored e-graph storing one shared e-class map
  `nodes`, one master `black` partition, and per-color `overlay` partitions (`main.tex:483-524`),
  with operations `blackUnion`, `coloredUnion`, `rebuildAll`, `addFreshENode`, and sibling-based
  colored e-matching `SiblingMatches`.

## Main results

* `Papers.arxiv_2305_19203.CloneFamily.coloredClass_eq_biUnion_black`: every colored e-class
  is a union of black e-classes (`main.tex:451`).
* `Papers.arxiv_2305_19203.coarseningEquivRepPartition` and `card_blackRep_eq_numComponents`:
  order-isomorphism between colored coarsenings and partitions on the `black.numComponents` black
  representatives (`main.tex:493-497`).
* `Papers.arxiv_2305_19203.ColoredEGraph.toCloneFamily_blackUnion`,
  `toCloneFamily_coloredUnion`, `toCloneFamily_rebuildAll`, `toCloneFamily_addFreshENode`, and
  `siblingMatches_iff_cloneMatches`: exact semantic equivalence between basic colored e-graph
  operations and clone semantics (`main.tex:114, 444-453, 490-509`).
* `Papers.arxiv_2305_19203.ColoredEGraph.monochromeInsert_and_coloredUnion_conservative_black`,
  `monochromeInsert_and_coloredUnion_conservative_other_color`, and
  `monochromeInsert_and_coloredUnion_termEquiv_sound`: soundness of inserting colored rewrite
  e-nodes into the shared black layer and unioning only in one color `c₀` (`main.tex:516-518`).
-/

public section

namespace Papers.arxiv_2305_19203

open FirstOrder FirstOrder.Language
open Cslib.DataStructure.DisjointSet

universe u v w z

/-! ### Clone Semantics (`main.tex:443-453`) -/

section CloneSemantics

/-- Reference clone semantics (`main.tex:443-453`): a base (black) e-graph paired with one
separate e-graph per color `c : C` sharing the same e-nodes and satisfying the coarsening
invariant `black.partition ≤ (color c).partition`. -/
@[ext]
structure CloneFamily (L : Language.{u, v}) (C : Type w) (n : ℕ) where
  /-- Base (black) e-graph representing the assumption-free congruence `≅`. -/
  black : EGraph L n
  /-- Separate clone e-graph for each color `c : C` representing `≅_c`. -/
  color : C → EGraph L n
  /-- Coarsening invariant: every black equivalence holds in every colored clone. -/
  coarsening : ∀ c : C, PartitionLe black.partition (color c).partition
  /-- Shared e-nodes across the black e-graph and all colored clones. -/
  sharedNodes : ∀ c : C, (color c).nodes = black.nodes

namespace CloneFamily

variable {L : Language.{u, v}} {C : Type w} {n : ℕ}

/-- Every colored e-class in clone semantics is the union of the black e-classes it contains
(`main.tex:451`). -/
theorem coloredClass_eq_biUnion_black (E : CloneFamily L C n) (c : C) (x : Fin n) :
    (E.color c).partition.classOf x =
      ((E.color c).partition.classOf x).biUnion E.black.partition.classOf :=
  classOf_eq_biUnion_of_partitionLe (E.coarsening c) x

/-- Every term represented in the black clone is represented in every colored clone. -/
theorem blackRepresents_imp_colorRepresents (E : CloneFamily L C n) (c : C)
    {e : Fin n} {t : L.Term Empty} (h : E.black.Represents e t) :
    (E.color c).Represents e t :=
  EGraph.represents_mono (E.coarsening c)
    (fun a ↦ by rw [E.sharedNodes c]) h

/-- Every term equivalence in the black clone holds in every colored clone. -/
theorem blackTermEquiv_imp_colorTermEquiv (E : CloneFamily L C n) (c : C)
    {t₁ t₂ : L.Term Empty} (h : E.black.TermEquiv t₁ t₂) :
    (E.color c).TermEquiv t₁ t₂ := by
  rcases EGraph.termEquiv_iff.mp h with ⟨e, h₁, h₂⟩
  exact EGraph.termEquiv_iff.mpr
    ⟨e, E.blackRepresents_imp_colorRepresents c h₁, E.blackRepresents_imp_colorRepresents c h₂⟩

/-- Black union in clone semantics (`main.tex:450`): merges `x` and `y` in `black` and in all
colored clones simultaneously. -/
def blackUnion (E : CloneFamily L C n) (x y : Fin n) : CloneFamily L C n where
  black := E.black.union x y
  color c := (E.color c).union x y
  coarsening c := by
    rw [EGraph.union_partition, EGraph.union_partition]
    exact merge_mono (E.coarsening c) x y
  sharedNodes c := by
    rw [EGraph.union_nodes, EGraph.union_nodes]
    exact E.sharedNodes c

@[simp]
theorem blackUnion_black (E : CloneFamily L C n) (x y : Fin n) :
    (E.blackUnion x y).black = E.black.union x y := by
  rfl

@[simp]
theorem blackUnion_color (E : CloneFamily L C n) (x y : Fin n) (c : C) :
    (E.blackUnion x y).color c = (E.color c).union x y := by
  rfl

/-- Colored union in clone semantics (`main.tex:452`): merges `x` and `y` only in the clone of
color `c₀`, leaving `black` and all other colors unchanged. -/
def coloredUnion [DecidableEq C] (E : CloneFamily L C n) (c₀ : C) (x y : Fin n) :
    CloneFamily L C n where
  black := E.black
  color c := if c = c₀ then (E.color c).union x y else E.color c
  coarsening c := by
    by_cases h : c = c₀
    · simp only [h, ↓reduceIte, EGraph.union_partition]
      exact partitionLe_trans (E.coarsening c₀) (partitionLe_merge (E.color c₀).partition x y)
    · simp only [h, ↓reduceIte]
      exact E.coarsening c
  sharedNodes c := by
    by_cases h : c = c₀
    · simp only [h, ↓reduceIte, EGraph.union_nodes]
      exact E.sharedNodes c₀
    · simp only [h, ↓reduceIte]
      exact E.sharedNodes c

@[simp]
theorem coloredUnion_black [DecidableEq C] (E : CloneFamily L C n) (c₀ : C) (x y : Fin n) :
    (E.coloredUnion c₀ x y).black = E.black := by
  rfl

@[simp]
theorem coloredUnion_color_self [DecidableEq C] (E : CloneFamily L C n) (c₀ : C) (x y : Fin n) :
    (E.coloredUnion c₀ x y).color c₀ = (E.color c₀).union x y := by
  simp [coloredUnion]

theorem coloredUnion_color_ne [DecidableEq C] (E : CloneFamily L C n) {c₀ c : C}
    (hne : c ≠ c₀) (x y : Fin n) :
    (E.coloredUnion c₀ x y).color c = E.color c := by
  simp [coloredUnion, hne]

/-- Rebuilding all clones simultaneously (`main.tex:453`). -/
def rebuildAll [∀ r, DecidableEq (L.Functions r)] (E : CloneFamily L C n) :
    CloneFamily L C n where
  black := E.black.rebuild
  color c := (E.color c).rebuild
  coarsening c :=
    EGraph.rebuild_mono (E.coarsening c) (fun a ↦ by rw [E.sharedNodes c])
  sharedNodes c := by
    rw [EGraph.rebuild_nodes, EGraph.rebuild_nodes]
    exact E.sharedNodes c

@[simp]
theorem rebuildAll_black [∀ r, DecidableEq (L.Functions r)] (E : CloneFamily L C n) :
    E.rebuildAll.black = E.black.rebuild := by
  rfl

@[simp]
theorem rebuildAll_color [∀ r, DecidableEq (L.Functions r)] (E : CloneFamily L C n) (c : C) :
    E.rebuildAll.color c = (E.color c).rebuild := by
  rfl

/-- Inserting a fresh e-node across all clones simultaneously (`main.tex:453`). -/
def addFreshENode [∀ r, DecidableEq (L.Functions r)]
    (E : CloneFamily L C n) (nd : ENode L (Fin n)) : CloneFamily L C (n + 1) where
  black := E.black.addFreshENode nd
  color c := (E.color c).addFreshENode nd
  coarsening c := by
    rw [EGraph.addFreshENode_partition, EGraph.addFreshENode_partition]
    exact extendPartition_mono (E.coarsening c)
  sharedNodes c := by
    funext a
    induction a using Fin.lastCases with
    | last => simp
    | cast e => simp [E.sharedNodes c]

@[simp]
theorem addFreshENode_black [∀ r, DecidableEq (L.Functions r)]
    (E : CloneFamily L C n) (nd : ENode L (Fin n)) :
    (E.addFreshENode nd).black = E.black.addFreshENode nd := by
  rfl

@[simp]
theorem addFreshENode_color [∀ r, DecidableEq (L.Functions r)]
    (E : CloneFamily L C n) (nd : ENode L (Fin n)) (c : C) :
    (E.addFreshENode nd).color c = (E.color c).addFreshENode nd := by
  rfl

/-- E-matching in color `c` under clone semantics (`main.tex:453`). -/
def ematchColor {V : Type z} (E : CloneFamily L C n) (c : C)
    (e : Fin n) (p : L.Term V) (σ : V → Fin n) : Prop :=
  (E.color c).Matches e p σ

/-- Characterization of `CloneFamily.ematchColor`. -/
theorem ematchColor_iff {V : Type z} (E : CloneFamily L C n) (c : C)
    (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    E.ematchColor c e p σ ↔ (E.color c).Matches e p σ :=
  Iff.rfl

end CloneFamily

end CloneSemantics

/-! ### Multi-Level Union-Find Correspondence (`main.tex:493-497`) -/

section MultiLevelUnionFind

variable {n : ℕ}

/-- The subtype of canonical representatives of a black partition `black : Partition n`
(`main.tex:496-497`). -/
abbrev BlackRep (black : Partition n) : Type :=
  { r : Fin n // partitionRep black r = r }

/-- Decidable partition on the canonical black representatives `BlackRep black`, modeling the
smaller per-color union-find layer sitting on top of the master black union-find
(`main.tex:493-497`). -/
@[ext]
structure RepPartition (black : Partition n) where
  /-- Boolean equivalence test between black representatives. -/
  rel : BlackRep black → BlackRep black → Bool
  /-- Reflexivity. -/
  refl : ∀ r, rel r r = true
  /-- Symmetry. -/
  symm : ∀ {r₁ r₂}, rel r₁ r₂ = true → rel r₂ r₁ = true
  /-- Transitivity. -/
  trans : ∀ {r₁ r₂ r₃}, rel r₁ r₂ = true → rel r₂ r₃ = true → rel r₁ r₃ = true

/-- Coarsening order on `RepPartition black`. -/
def RepPartitionLe {black : Partition n} (p q : RepPartition black) : Prop :=
  ∀ r₁ r₂, p.rel r₁ r₂ = true → q.rel r₁ r₂ = true

/-- The number of canonical black representatives equals `black.numComponents` (always `≤ n`),
formalizing that each per-color union-find operates only over black representatives
(`main.tex:496-497`). -/
theorem card_blackRep_eq_numComponents (black : Partition n) :
    Fintype.card (BlackRep black) = black.numComponents := by
  rw [← card_image_partitionRep black]
  refine Fintype.card_of_bijective (f := fun r : BlackRep black ↦
      (⟨r.1, Finset.mem_image.mpr ⟨r.1, Finset.mem_univ r.1, r.2⟩⟩ :
        { x // x ∈ Finset.univ.image (partitionRep black) })) ?_ |>.trans (Fintype.card_coe _)
  constructor
  · intro a b hab
    exact Subtype.ext (congrArg (fun z ↦ z.1) hab)
  · rintro ⟨x, hx⟩
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact ⟨⟨partitionRep black y, partitionRep_idem black y⟩, rfl⟩

/-- Project a coarsening `q ≥ black` down to a `RepPartition black` over black representatives. -/
def toRepPartition {black : Partition n} (q : { p : Partition n // PartitionLe black p }) :
    RepPartition black where
  rel r₁ r₂ := q.1.rel r₁.1 r₂.1
  refl r := q.1.refl r.1
  symm h := q.1.symm h
  trans h₁ h₂ := q.1.trans h₁ h₂

/-- Lift a `RepPartition black` over black representatives back to a full coarsening of `black`
on `Fin n`. -/
def ofRepPartition {black : Partition n} (p : RepPartition black) :
    { q : Partition n // PartitionLe black q } :=
  ⟨{ rel x y := p.rel ⟨partitionRep black x, partitionRep_idem black x⟩
        ⟨partitionRep black y, partitionRep_idem black y⟩
     refl x := p.refl _
     symm h := p.symm h
     trans h₁ h₂ := p.trans h₁ h₂ },
   partitionLe_intro fun x y hxy ↦ by
     dsimp only
     have hrep : partitionRep black x = partitionRep black y :=
       (partitionRep_eq_iff black x y).mpr hxy
     have hsub : (⟨partitionRep black x, partitionRep_idem black x⟩ : BlackRep black) =
         ⟨partitionRep black y, partitionRep_idem black y⟩ := Subtype.ext hrep
     rw [hsub]
     exact p.refl _⟩

/-- Bijective lattice correspondence (`main.tex:493-497`): coarsenings of the master black partition
`black` are in exact bijection with partitions over the canonical black representatives
`BlackRep black`. -/
def coarseningEquivRepPartition (black : Partition n) :
    { q : Partition n // PartitionLe black q } ≃ RepPartition black where
  toFun := toRepPartition
  invFun := ofRepPartition
  left_inv := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    ext x y
    change q.rel (partitionRep black x) (partitionRep black y) = q.rel x y
    refine Bool.eq_iff_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact q.trans (hq.rel (rel_partitionRep black x))
        (q.trans h (hq.rel (partitionRep_rel black y)))
    · exact q.trans (hq.rel (partitionRep_rel black x))
        (q.trans h (hq.rel (rel_partitionRep black y)))
  right_inv := by
    intro p
    ext r₁ r₂
    change p.rel ⟨partitionRep black r₁.1, partitionRep_idem black r₁.1⟩
      ⟨partitionRep black r₂.1, partitionRep_idem black r₂.1⟩ = p.rel r₁ r₂
    have h₁ : (⟨partitionRep black r₁.1, partitionRep_idem black r₁.1⟩ : BlackRep black) = r₁ :=
      Subtype.ext r₁.2
    have h₂ : (⟨partitionRep black r₂.1, partitionRep_idem black r₂.1⟩ : BlackRep black) = r₂ :=
      Subtype.ext r₂.2
    rw [h₁, h₂]

/-- `coarseningEquivRepPartition` is an order-isomorphism between coarsenings of `black` and
partitions on black representatives. -/
theorem coarseningEquivRepPartition_le_iff (black : Partition n)
    (q₁ q₂ : { q : Partition n // PartitionLe black q }) :
    PartitionLe q₁.1 q₂.1 ↔
      RepPartitionLe (coarseningEquivRepPartition black q₁)
        (coarseningEquivRepPartition black q₂) := by
  constructor
  · intro h r₁ r₂ hr
    exact h.rel hr
  · intro h
    refine partitionLe_intro fun x y hxy ↦ ?_
    have hr : q₁.1.rel (partitionRep black x) (partitionRep black y) = true :=
      q₁.1.trans (q₁.2.rel (partitionRep_rel black x))
        (q₁.1.trans hxy (q₁.2.rel (rel_partitionRep black y)))
    have hr₂ := h ⟨partitionRep black x, partitionRep_idem black x⟩
      ⟨partitionRep black y, partitionRep_idem black y⟩ hr
    exact q₂.1.trans (q₂.2.rel (rel_partitionRep black x))
      (q₂.1.trans hr₂ (q₂.2.rel (partitionRep_rel black y)))

end MultiLevelUnionFind

/-! ### Basic Colored E-Graph & Equivalence with Clone Semantics (`main.tex:483-524`) -/

section BasicColoredEGraph

/-- Basic colored e-graph (`main.tex:483-524`): stores a single shared black e-class map `nodes`,
a master `black` union-find partition, and per-color `overlay` partitions representing additional
unions in each color layer. -/
@[ext]
structure ColoredEGraph (L : Language.{u, v}) (C : Type w) (n : ℕ) where
  /-- Master (black) equivalence relation on e-class IDs. -/
  black : Partition n
  /-- Per-color overlay equivalence relations recording color-specific unions. -/
  overlay : C → Partition n
  /-- Single shared e-class map (all e-nodes live in the black layer). -/
  nodes : Fin n → Finset (ENode L (Fin n))

namespace ColoredEGraph

variable {L : Language.{u, v}} {C : Type w} {n : ℕ}

/-- Effective equivalence relation of color `c`: the lattice join of `black` and `overlay c`. -/
def colorPartition (G : ColoredEGraph L C n) (c : C) : Partition n :=
  partitionJoin G.black (G.overlay c)

/-- Characterization of `ColoredEGraph.colorPartition` as `partitionJoin`. -/
theorem colorPartition_eq_join (G : ColoredEGraph L C n) (c : C) :
    G.colorPartition c = partitionJoin G.black (G.overlay c) := by
  rfl

/-- Coarsening invariant: `G.colorPartition c` always coarsens `G.black`. -/
theorem black_le_colorPartition (G : ColoredEGraph L C n) (c : C) :
    PartitionLe G.black (G.colorPartition c) :=
  partitionLe_join_left G.black (G.overlay c)

/-- Effective black e-graph view of `G`. -/
def blackEGraph (G : ColoredEGraph L C n) : EGraph L n where
  partition := G.black
  nodes := G.nodes

/-- Effective colored e-graph view of `G` for color `c`. -/
def colorEGraph (G : ColoredEGraph L C n) (c : C) : EGraph L n where
  partition := G.colorPartition c
  nodes := G.nodes

@[simp]
theorem blackEGraph_partition (G : ColoredEGraph L C n) : G.blackEGraph.partition = G.black := by
  rfl

@[simp]
theorem blackEGraph_nodes (G : ColoredEGraph L C n) : G.blackEGraph.nodes = G.nodes := by
  rfl

@[simp]
theorem colorEGraph_partition (G : ColoredEGraph L C n) (c : C) :
    (G.colorEGraph c).partition = G.colorPartition c := by
  rfl

@[simp]
theorem colorEGraph_nodes (G : ColoredEGraph L C n) (c : C) :
    (G.colorEGraph c).nodes = G.nodes := by
  rfl

/-- Clone-semantics projection of a colored e-graph (`main.tex:443-453, 490`). -/
def toCloneFamily (G : ColoredEGraph L C n) : CloneFamily L C n where
  black := G.blackEGraph
  color c := G.colorEGraph c
  coarsening c := G.black_le_colorPartition c
  sharedNodes _ := rfl

@[simp]
theorem toCloneFamily_black (G : ColoredEGraph L C n) : G.toCloneFamily.black = G.blackEGraph := by
  rfl

@[simp]
theorem toCloneFamily_color (G : ColoredEGraph L C n) (c : C) :
    G.toCloneFamily.color c = G.colorEGraph c := by
  rfl

/-- Black union on a colored e-graph (`main.tex:495`): updates only the master `black` partition,
leaving all per-color overlays untouched while automatically propagating to every color layer. -/
def blackUnion (G : ColoredEGraph L C n) (x y : Fin n) : ColoredEGraph L C n where
  black := G.black.merge x y
  overlay := G.overlay
  nodes := G.nodes

/-- Colored union in color `c₀` (`main.tex:490, 496`): merges `x` and `y` only in `overlay c₀`. -/
def coloredUnion [DecidableEq C] (G : ColoredEGraph L C n) (c₀ : C) (x y : Fin n) :
    ColoredEGraph L C n where
  black := G.black
  overlay c := if c = c₀ then (G.overlay c).merge x y else G.overlay c
  nodes := G.nodes

/-- Full congruence-closure rebuilding of a colored e-graph (`main.tex:504-509`): rebuilds the
black e-graph and each color's congruence relation using the shared e-nodes. -/
def rebuildAll [∀ r, DecidableEq (L.Functions r)] (G : ColoredEGraph L C n) :
    ColoredEGraph L C n where
  black := G.blackEGraph.rebuild.partition
  overlay c := (G.colorEGraph c).rebuild.partition
  nodes := G.nodes

/-- Monochrome insertion of a fresh e-node `nd` into the shared black layer (`main.tex:491,
516-518`). -/
def addFreshENode [∀ r, DecidableEq (L.Functions r)]
    (G : ColoredEGraph L C n) (nd : ENode L (Fin n)) : ColoredEGraph L C (n + 1) where
  black := extendPartition G.black
  overlay c := extendPartition (G.overlay c)
  nodes := (G.blackEGraph.addFreshENode nd).nodes

/-- Fundamental equivalence for black union (`main.tex:450, 495`): merging in the master black
partition alone matches clone semantics across `black` and all colors simultaneously. -/
theorem toCloneFamily_blackUnion (G : ColoredEGraph L C n) (x y : Fin n) :
    (G.blackUnion x y).toCloneFamily = G.toCloneFamily.blackUnion x y := by
  apply CloneFamily.ext
  · apply EGraph.ext
    · simp [blackUnion]
    · simp [blackUnion]
  · funext c
    apply EGraph.ext
    · simp only [toCloneFamily_color, colorEGraph_partition, colorPartition, blackUnion,
        CloneFamily.blackUnion_color, EGraph.union_partition]
      exact partitionJoin_merge_left G.black (G.overlay c) x y
    · simp [blackUnion]

/-- Fundamental equivalence for colored union (`main.tex:452, 490`): updating only `overlay c₀`
matches clone semantics across `black`, `c₀`, and all other colors. -/
theorem toCloneFamily_coloredUnion [DecidableEq C]
    (G : ColoredEGraph L C n) (c₀ : C) (x y : Fin n) :
    (G.coloredUnion c₀ x y).toCloneFamily = G.toCloneFamily.coloredUnion c₀ x y := by
  apply CloneFamily.ext
  · rfl
  · funext c
    by_cases h : c = c₀
    · subst h
      apply EGraph.ext
      · simp only [toCloneFamily_color, colorEGraph_partition, colorPartition, coloredUnion,
          ↓reduceIte, CloneFamily.coloredUnion_color_self, EGraph.union_partition]
        exact partitionJoin_merge_right G.black (G.overlay c) x y
      · simp [coloredUnion]
    · apply EGraph.ext
      · simp [coloredUnion, colorEGraph, colorPartition, CloneFamily.coloredUnion_color_ne, h]
      · simp [coloredUnion, CloneFamily.coloredUnion_color_ne, h]

/-- Fundamental equivalence for congruence-closure rebuilding (`main.tex:453, 504-509`). -/
theorem toCloneFamily_rebuildAll [∀ r, DecidableEq (L.Functions r)] (G : ColoredEGraph L C n) :
    G.rebuildAll.toCloneFamily = G.toCloneFamily.rebuildAll := by
  apply CloneFamily.ext
  · apply EGraph.ext
    · rfl
    · simp [rebuildAll, blackEGraph]
  · funext c
    apply EGraph.ext
    · change partitionJoin G.blackEGraph.rebuild.partition (G.colorEGraph c).rebuild.partition =
        (G.colorEGraph c).rebuild.partition
      refine partitionJoin_of_le_right ?_
      exact EGraph.rebuild_mono (G.black_le_colorPartition c) (fun _ ↦ Finset.Subset.refl _)
    · simp [rebuildAll, colorEGraph]

/-- Fundamental equivalence for monochrome insertion (`main.tex:453, 491`). -/
theorem toCloneFamily_addFreshENode [∀ r, DecidableEq (L.Functions r)]
    (G : ColoredEGraph L C n) (nd : ENode L (Fin n)) :
    (G.addFreshENode nd).toCloneFamily = G.toCloneFamily.addFreshENode nd := by
  apply CloneFamily.ext
  · apply EGraph.ext
    · simp [addFreshENode]
    · rfl
  · funext c
    apply EGraph.ext
    · simp only [toCloneFamily_color, colorEGraph_partition, colorPartition, addFreshENode,
        CloneFamily.addFreshENode_color, EGraph.addFreshENode_partition]
      exact (extendPartition_join G.black (G.overlay c)).symm
    · funext a
      induction a using Fin.lastCases with
      | last => simp [addFreshENode]
      | cast e => simp [addFreshENode]

/-- The `$c$-color siblings` of an e-class `e`: all black e-class IDs equivalent to `e` in color
`c` (`main.tex:501-502`). -/
def colorSiblings (G : ColoredEGraph L C n) (c : C) (e : Fin n) : Finset (Fin n) :=
  (G.colorPartition c).classOf e

/-- Membership in `colorSiblings`. -/
theorem mem_colorSiblings_iff (G : ColoredEGraph L C n) (c : C) (e e' : Fin n) :
    e' ∈ G.colorSiblings c e ↔ (G.colorPartition c).rel e e' = true :=
  Partition.mem_classOf

/-- Basic sibling-based colored e-matching (`main.tex:499-502`): searches only the shared black
e-class map `G.nodes` on demand by collecting `$c$-color siblings` at each node. -/
inductive SiblingMatches {V : Type z} (G : ColoredEGraph L C n) (c : C) :
    Fin n → L.Term V → (V → Fin n) → Prop
  | var {e : Fin n} {v : V} {σ : V → Fin n}
      (hsib : σ v ∈ G.colorSiblings c e) :
      SiblingMatches G c e (.var v) σ
  | func {e e' : Fin n} {r : ℕ} {f : L.Functions r} {cs : Fin r → Fin n}
      {ps : Fin r → L.Term V} {σ : V → Fin n}
      (hsib : e' ∈ G.colorSiblings c e)
      (hmem : (ENode.mk r f cs) ∈ G.nodes e')
      (hargs : ∀ i, SiblingMatches G c (cs i) (ps i) σ) :
      SiblingMatches G c e (.func f ps) σ

/-- Soundness and completeness of basic colored e-matching (`main.tex:453, 499-502`):
sibling-based top-down matching over the black e-class map produces the exact same matches as
e-matching on the separate color-`c` clone e-graph. -/
theorem siblingMatches_iff_cloneMatches {V : Type z} (G : ColoredEGraph L C n) (c : C)
    (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    G.SiblingMatches c e p σ ↔ G.toCloneFamily.ematchColor c e p σ := by
  constructor
  · intro h
    induction h with
    | var hsib =>
      exact EGraph.Matches.var ((G.mem_colorSiblings_iff c _ _).mp hsib)
    | func hsib hmem _ ih =>
      exact EGraph.Matches.func ((G.mem_colorSiblings_iff c _ _).mp hsib) hmem ih
  · intro h
    rw [CloneFamily.ematchColor_iff, toCloneFamily_color] at h
    induction h with
    | var hrel =>
      exact SiblingMatches.var ((G.mem_colorSiblings_iff c _ _).mpr hrel)
    | func hrel hmem _ ih =>
      exact SiblingMatches.func ((G.mem_colorSiblings_iff c _ _).mpr hrel) hmem ih

/-! ### Soundness of Monochrome Insertion into Black Layer (`main.tex:516-518`) -/

/-- Monochrome insertion into black followed by a colored union in `c₀` and full rebuild is
conservative on the black partition (`main.tex:516-518`): no two previously distinct black
e-classes become equivalent. -/
theorem monochromeInsert_and_coloredUnion_conservative_black
    [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    {G : ColoredEGraph L C n} (hcong : G.blackEGraph.IsCongruent)
    (nd : ENode L (Fin n)) (c₀ : C) (target : Fin n) (x y : Fin n) :
    (((G.addFreshENode nd).coloredUnion c₀ (Fin.last n) target.castSucc).rebuildAll).black.rel
      x.castSucc y.castSucc = G.black.rel x y := by
  have hclone :=
    congrArg (fun E ↦ E.black.partition.rel x.castSucc y.castSucc)
      (((G.addFreshENode nd).coloredUnion c₀ (Fin.last n)
        target.castSucc).toCloneFamily_rebuildAll)
  rw [toCloneFamily_black, blackEGraph_partition, CloneFamily.rebuildAll_black,
    toCloneFamily_coloredUnion, CloneFamily.coloredUnion_black, toCloneFamily_addFreshENode,
    CloneFamily.addFreshENode_black, toCloneFamily_black] at hclone
  rw [hclone]
  exact EGraph.addFreshENode_rebuild_conservative hcong nd x y

/-- Monochrome insertion into black followed by a colored union in `c₀` and full rebuild is
conservative on every other color `c ≠ c₀` (`main.tex:516-518`): no two previously distinct
color-`c` e-classes become equivalent. -/
theorem monochromeInsert_and_coloredUnion_conservative_other_color
    [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    {G : ColoredEGraph L C n} {c₀ c : C} (hne : c ≠ c₀)
    (hcong : (G.colorEGraph c).IsCongruent)
    (nd : ENode L (Fin n)) (target : Fin n) (x y : Fin n) :
    ((((G.addFreshENode nd).coloredUnion c₀ (Fin.last n) target.castSucc).rebuildAll).colorPartition
      c).rel x.castSucc y.castSucc = (G.colorPartition c).rel x y := by
  have hclone :=
    congrArg (fun E ↦ (E.color c).partition.rel x.castSucc y.castSucc)
      (((G.addFreshENode nd).coloredUnion c₀ (Fin.last n)
        target.castSucc).toCloneFamily_rebuildAll)
  rw [toCloneFamily_color, colorEGraph_partition, CloneFamily.rebuildAll_color,
    toCloneFamily_coloredUnion, CloneFamily.coloredUnion_color_ne _ hne,
    toCloneFamily_addFreshENode, CloneFamily.addFreshENode_color, toCloneFamily_color] at hclone
  rw [hclone]
  exact EGraph.addFreshENode_rebuild_conservative hcong nd x y

/-- Term-level soundness of monochrome insertion (`main.tex:516-518`): inserting a rewrite RHS
e-node `nd` into the shared black layer, merging it with `target` in color `c₀`, and rebuilding
never equates two pre-existing ground terms in any other congruent color `c ≠ c₀` unless they
were already equivalent in color `c`. -/
theorem monochromeInsert_and_coloredUnion_termEquiv_sound
    [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    {G : ColoredEGraph L C n} {c₀ c : C} (hne : c ≠ c₀)
    (hcong : (G.colorEGraph c).IsCongruent)
    (nd : ENode L (Fin n)) (target : Fin n)
    {t₁ t₂ : L.Term Empty}
    (ht₁ : t₁ ∈ (G.colorEGraph c).RepresentedTerms)
    (ht₂ : t₂ ∈ (G.colorEGraph c).RepresentedTerms)
    (heq : (((G.addFreshENode nd).coloredUnion c₀ (Fin.last n) target.castSucc).rebuildAll
      |>.colorEGraph c).TermEquiv t₁ t₂) :
    (G.colorEGraph c).TermEquiv t₁ t₂ := by
  rcases EGraph.mem_representedTerms_iff.mp ht₁ with ⟨e₁, he₁⟩
  rcases EGraph.mem_representedTerms_iff.mp ht₂ with ⟨e₂, he₂⟩
  set G' := ((G.addFreshENode nd).coloredUnion c₀ (Fin.last n) target.castSucc).rebuildAll
  have hclone : G'.toCloneFamily.color c = ((G.colorEGraph c).addFreshENode nd).rebuild := by
    rw [toCloneFamily_rebuildAll, CloneFamily.rebuildAll_color, toCloneFamily_coloredUnion,
      CloneFamily.coloredUnion_color_ne _ hne, toCloneFamily_addFreshENode,
      CloneFamily.addFreshENode_color, toCloneFamily_color]
  have hEqGraph : G'.colorEGraph c = ((G.colorEGraph c).addFreshENode nd).rebuild := by
    simpa only [toCloneFamily_color] using hclone
  have hcong' : (G'.colorEGraph c).IsCongruent := by
    rw [hEqGraph]
    exact EGraph.rebuild_isCongruent _
  have hrep1' : (G'.colorEGraph c).Represents e₁.castSucc t₁ := by
    rw [hEqGraph]
    exact EGraph.represents_mono (EGraph.partitionLe_rebuild _)
      (fun _ ↦ by rw [EGraph.rebuild_nodes])
      (EGraph.addFreshENode_represents_castSucc (G.colorEGraph c) nd he₁)
  have hrep2' : (G'.colorEGraph c).Represents e₂.castSucc t₂ := by
    rw [hEqGraph]
    exact EGraph.represents_mono (EGraph.partitionLe_rebuild _)
      (fun _ ↦ by rw [EGraph.rebuild_nodes])
      (EGraph.addFreshENode_represents_castSucc (G.colorEGraph c) nd he₂)
  rcases EGraph.termEquiv_iff.mp heq with ⟨e, hre₁, hre₂⟩
  have hr₁ := EGraph.represents_unique_of_isCongruent hcong' hrep1' hre₁
  have hr₂ := EGraph.represents_unique_of_isCongruent hcong' hre₂ hrep2'
  have hr₁₂ : (G'.colorPartition c).rel e₁.castSucc e₂.castSucc = true :=
    (G'.colorPartition c).trans hr₁ hr₂
  have hcons := monochromeInsert_and_coloredUnion_conservative_other_color
    hne hcong nd target e₁ e₂
  have hrel : (G.colorPartition c).rel e₁ e₂ = true := by
    rw [← hcons]
    exact hr₁₂
  exact EGraph.termEquiv_iff.mpr ⟨e₁, he₁, EGraph.represents_of_rel hrel he₂⟩

end ColoredEGraph

end BasicColoredEGraph

end Papers.arxiv_2305_19203
