module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Wheeler, "Unlimited Category
   Theories for Mathematics are Inconsistent: A Discussion of Michael Ernst's "The Prospects for
   Unlimited Category Theory: Doing What Remains to be Done"", arXiv:2301.10952,
   https://arxiv.org/abs/2301.10952v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# The Elementary Topos of Reflexive Directed Graphs

This module formalizes Subsections 2.2 and 2.3 of William H. Wheeler's paper
*Unlimited Category Theories for Mathematics are Inconsistent* (`arXiv:2301.10952v1`) in Lean with
standard axioms. Reflexive directed graphs (rgraphs) and rgraph morphisms are modeled directly on
Mathlib's bundled category `CategoryTheory.ReflQuiv.{u, u}`, and the Lawvere–Tierney topos
conclusion is proved on `CategoryTheory.IsElementaryTopos`.

## Main declarations

- `Papers.arxiv_2301_10952.RGraph`, `Papers.arxiv_2301_10952.RGraphEdge`,
  `Papers.arxiv_2301_10952.distinguishedEdge`, `Papers.arxiv_2301_10952.mapRGraphEdge`,
  `Papers.arxiv_2301_10952.rgraphEdgeFiberEquiv`, `Papers.arxiv_2301_10952.rgraphAsRGraph`:
  reflexive directed graphs, total edge bundle with source/target projections, distinguished loops,
  action of rgraph morphisms on edges, and self-enrichment of `RGraph.{u}` as a reflexive quiver in
  the next universe.
- `Papers.arxiv_2301_10952.terminalRGraph`, `Papers.arxiv_2301_10952.isTerminalTerminalRGraph`,
  `Papers.arxiv_2301_10952.emptyRGraph`, `Papers.arxiv_2301_10952.isInitialEmptyRGraph`,
  `Papers.arxiv_2301_10952.globalElementEquiv`, `Papers.arxiv_2301_10952.walkingEdgeRGraph`,
  `Papers.arxiv_2301_10952.walkingEdgeHomEquiv`: terminal and initial rgraphs, global-element
  representation of vertices, and representation of edges by morphisms from the walking edge $E$.
- `Papers.arxiv_2301_10952.IsComplete`, `Papers.arxiv_2301_10952.IsTournament`,
  `Papers.arxiv_2301_10952.IsDiscrete`,
  `Papers.arxiv_2301_10952.isDiscrete_iff_eq_distinguishedEdge`,
  `Papers.arxiv_2301_10952.discreteTwoRGraph`,
  `Papers.arxiv_2301_10952.isDiscrete_discreteTwoRGraph`,
  `Papers.arxiv_2301_10952.not_isComplete_discreteTwoRGraph`,
  `Papers.arxiv_2301_10952.axiomOfChoiceForDiscrete`,
  `Papers.arxiv_2301_10952.axiomOfChoiceForDiscrete_iff`,
  `Papers.arxiv_2301_10952.axiomOfChoiceForDiscrete_nondegenerate_witness`,
  `Papers.arxiv_2301_10952.not_axiomOfChoiceForDiscrete_emptyRGraph`: complete, tournament, and
  discrete rgraphs, distinguished-edge characterization, the 2-vertex discrete rgraph, choice for
  morphisms into discrete rgraphs with its exact necessary-and-sufficient condition and
  non-degenerate witness, and the empty-domain counterexample.
- `Papers.arxiv_2301_10952.piRGraph`, `Papers.arxiv_2301_10952.prodRGraph`,
  `Papers.arxiv_2301_10952.equalizerRGraph`, `Papers.arxiv_2301_10952.expRGraph`,
  `Papers.arxiv_2301_10952.mono_iff_injective`, `Papers.arxiv_2301_10952.truthValueRGraph`,
  `Papers.arxiv_2301_10952.truthValueClassifier`,
  `Papers.arxiv_2301_10952.rgraph_isElementaryTopos`: small products, binary products,
  equalizers, small and finite limits, Cartesian closedness, monomorphism characterization, the
  2-vertex 5-edge truth-value rgraph, subobject classifier, and elementary topos structure.

## Source correspondence

- `Ernst.tex`, Subsection 2.2:
  - Definition 2.3 and Definition 2.4: `RGraph`, `RGraphEdge`, `RGraphEdge.src`,
    `RGraphEdge.tgt`, `distinguishedEdge`, `mapRGraphEdge`, `rgraphEdgeFiberEquiv`.
  - Proposition 2.5: `rgraph_id_obj`, `rgraph_id_map`, `rgraph_comp_obj`, `rgraph_comp_map`.
  - Proposition 2.6: `rgraphAsRGraph`, `rgraphAsRGraph_coe`, `rgraphAsRGraph_hom`,
    `rgraphAsRGraph_id`.
- `Ernst.tex`, Subsection 2.3:
  - Lemma 2.7 and global elements: `terminalRGraph`, `bangOne`, `terminalFrom`,
    `isTerminalTerminalRGraph`, `globalElementOfVertex`, `globalElementEquiv`,
    `globalElementEquivOfIsTerminal`.
  - Definition 2.9 and edge representation: `walkingEdgeRGraph`, `sVert`, `tVert`, `edgeOneE`,
    `walkingEdgeHomEquiv`.
  - Definition 2.10: `IsComplete`, `isComplete_iff_unique_walkingEdgeHom`, `IsTournament`,
    `isTournament_iff`, `IsDiscrete`, `isDiscrete_iff_eq_distinguishedEdge`,
    `discreteTwoRGraph`, `isDiscrete_discreteTwoRGraph`, `not_isComplete_discreteTwoRGraph`.
  - Principle 2.11: `axiomOfChoiceForDiscrete`,
    `axiomOfChoiceForDiscrete_of_imp`, `axiomOfChoiceForDiscrete_iff`,
    `axiomOfChoiceForDiscrete_nondegenerate_witness`, `not_axiomOfChoiceForDiscrete_emptyRGraph`.
  - Lemma 2.12: `piRGraph`, `instHasProductsRGraph`, `rgraph_hasProducts`, `prodRGraph`,
    `equalizerRGraph`, `instHasLimitsRGraph`, `instHasFiniteLimitsRGraph`,
    `instCartesianMonoidalCategoryRGraph`.
  - Lemma 2.13: `expRGraph`, `expEval`, `expCurryEquiv`, `instMonoidalClosedRGraph`,
    `rgraph_hasExponentials`.
  - Definition 2.14, Lemma 2.15, and Observation 2.16: `mono_iff_injective`,
    `truthValueRGraph`, `truthMorphism`, `truthChar`, `truthValueClassifier`,
    `instHasSubobjectClassifierRGraph`, `rgraph_hasSubobjectClassifier`,
    `instIsElementaryToposRGraph`, `rgraph_isElementaryTopos`.

## Formalization Notes

In `arXiv:2301.10952v1`, Principle 2.11 states without a
domain-nonemptiness condition that for every rgraph morphism $f : G \to D$ into a discrete rgraph
$D$ there exists an rgraph morphism $h : D \to G$ satisfying $f \circ h \circ f = f$. Because the
category $\mathbf{RGraph}$ is an elementary topos, it possesses an empty initial rgraph
`emptyRGraph` with no vertices; for the unique morphism $f : \mathrm{emptyRGraph} \to
\mathrm{terminalRGraph}$ into the discrete terminal rgraph, there is no morphism
$h : \mathrm{terminalRGraph} \to \mathrm{emptyRGraph}$ (`not_axiomOfChoiceForDiscrete_emptyRGraph`).
Supplying the standard nonemptiness guard `[Nonempty G]` (or more generally
`Nonempty D → Nonempty G`, which also covers empty $D$) yields the unconditionally proved theorems
`axiomOfChoiceForDiscrete` and `axiomOfChoiceForDiscrete_of_imp` under standard Lean axioms.
-/

public section

universe u

namespace Papers.arxiv_2301_10952

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### 1. Reflexive Directed Graphs, Edges, Morphisms, and Self-Enrichment -/

private theorem homOfEq_eq_self {V : Type u} [Quiver.{u} V] {x y : V}
    (φ : x ⟶ y) (hx : x = x) (hy : y = y) : Quiver.homOfEq φ hx hy = φ := by
  obtain rfl : hx = rfl := Subsingleton.elim _ _
  obtain rfl : hy = rfl := Subsingleton.elim _ _
  rfl

private theorem sigma_homOfEq_eq {V : Type u} [Quiver.{u} V] {a a' b b' : V}
    (φ : a ⟶ b) (φ' : a' ⟶ b') (ha : a' = a) (hb : b' = b)
    (h : (⟨a, b, φ⟩ : Σ x y : V, x ⟶ y) = ⟨a', b', φ'⟩) : φ = Quiver.homOfEq φ' ha hb := by
  subst ha hb; simpa using h

private theorem eq_of_homOfEq_subsingleton {V : Type u} [Quiver.{u} V]
    {u₁ u₂ b₁ b₂ : V} [Subsingleton (b₁ ⟶ b₂)]
    (hu₁ : u₁ = b₁) (hu₂ : u₂ = b₂) (φ₁ φ₂ : u₁ ⟶ u₂) : φ₁ = φ₂ :=
  Quiver.homOfEq_injective hu₁ hu₂ (Subsingleton.elim _ _)

/-- The category of reflexive, directed graphs (`rgraphs`) at universe level `u`, realized as
Mathlib's bundled category `CategoryTheory.ReflQuiv.{u, u}`. -/
abbrev RGraph : Type (u + 1) := CategoryTheory.ReflQuiv.{u, u}

private theorem map_homOfEq {U X : RGraph.{u}} (M : U ⟶ X)
    {a a' b b' : U} (e : a ⟶ b) (ha : a = a') (hb : b = b') :
    M.map (Quiver.homOfEq e ha hb) =
      Quiver.homOfEq (M.map e) (congrArg M.obj ha) (congrArg M.obj hb) := by
  subst ha hb; rfl

/-- The total type of directed edges of an rgraph `G`, bundling each edge with its source and
target vertices. -/
abbrev RGraphEdge (G : RGraph.{u}) : Type u := Σ x y : G, (x ⟶ y)

/-- Source vertex of a directed edge in an rgraph `G`. -/
@[expose, nolint defsWithUnderscore]
def RGraphEdge.src {G : RGraph.{u}} (e : RGraphEdge G) : G := e.1

/-- Target vertex of a directed edge in an rgraph `G`. -/
@[expose, nolint defsWithUnderscore]
def RGraphEdge.tgt {G : RGraph.{u}} (e : RGraphEdge G) : G := e.2.1

/-- Underlying typed arrow `e.src ⟶ e.tgt` of a total edge `e : RGraphEdge G`. -/
@[expose, nolint defsWithUnderscore]
def RGraphEdge.arrow {G : RGraph.{u}} (e : RGraphEdge G) : e.src ⟶ e.tgt := e.2.2

/-- Source projection of a constructed edge `⟨x, y, φ⟩` is `x`. -/
@[simp]
theorem RGraphEdge.src_mk {G : RGraph.{u}} (x y : G) (φ : x ⟶ y) :
    RGraphEdge.src (G := G) ⟨x, y, φ⟩ = x := rfl

/-- Target projection of a constructed edge `⟨x, y, φ⟩` is `y`. -/
@[simp]
theorem RGraphEdge.tgt_mk {G : RGraph.{u}} (x y : G) (φ : x ⟶ y) :
    RGraphEdge.tgt (G := G) ⟨x, y, φ⟩ = y := rfl

/-- Equivalence between the fiber of `RGraphEdge G` over endpoints `(x, y)` and the quiver hom-type
`x ⟶ y`, witnessing equivalence between incidence-map and hom-family presentations of rgraphs. -/
def rgraphEdgeFiberEquiv (G : RGraph.{u}) (x y : G) :
    { e : RGraphEdge G // e.src = x ∧ e.tgt = y } ≃ (x ⟶ y) where
  toFun e := Quiver.homOfEq e.1.2.2 e.2.1 e.2.2
  invFun φ := ⟨⟨x, y, φ⟩, rfl, rfl⟩
  left_inv := by rintro ⟨⟨a, b, φ⟩, rfl, rfl⟩; rfl
  right_inv _ := rfl

/-- The distinguished reflexive loop edge $l_v$ at a vertex $v$ of an rgraph `G`. -/
@[expose, nolint defsWithUnderscore]
def distinguishedEdge (G : RGraph.{u}) (v : G) : RGraphEdge G := ⟨v, v, 𝟙rq v⟩

/-- Definitional unfolding of `distinguishedEdge G v`. -/
theorem distinguishedEdge_def (G : RGraph.{u}) (v : G) :
    distinguishedEdge G v = ⟨v, v, 𝟙rq v⟩ := rfl

/-- The source vertex of the distinguished edge $l_v$ is $v$. -/
@[simp, grind =]
theorem src_distinguishedEdge (G : RGraph.{u}) (v : G) :
    (distinguishedEdge G v).src = v := rfl

/-- The target vertex of the distinguished edge $l_v$ is $v$. -/
@[simp, grind =]
theorem tgt_distinguishedEdge (G : RGraph.{u}) (v : G) :
    (distinguishedEdge G v).tgt = v := rfl

/-- Action of an rgraph morphism `M : G ⟶ H` on the total edge type `RGraphEdge G`. -/
@[expose, nolint defsWithUnderscore]
def mapRGraphEdge {G H : RGraph.{u}} (M : G ⟶ H) (e : RGraphEdge G) : RGraphEdge H :=
  ⟨M.obj e.1, M.obj e.2.1, M.map e.2.2⟩

/-- Definitional unfolding of `mapRGraphEdge M e`. -/
theorem mapRGraphEdge_def {G H : RGraph.{u}} (M : G ⟶ H) (e : RGraphEdge G) :
    mapRGraphEdge M e = ⟨M.obj e.1, M.obj e.2.1, M.map e.2.2⟩ := rfl

/-- An rgraph morphism maps the source vertex of every edge to the source of its image edge. -/
@[simp, grind =]
theorem src_mapRGraphEdge {G H : RGraph.{u}} (M : G ⟶ H) (e : RGraphEdge G) :
    (mapRGraphEdge M e).src = M.obj e.src := rfl

/-- An rgraph morphism maps the target vertex of every edge to the target of its image edge. -/
@[simp, grind =]
theorem tgt_mapRGraphEdge {G H : RGraph.{u}} (M : G ⟶ H) (e : RGraphEdge G) :
    (mapRGraphEdge M e).tgt = M.obj e.tgt := rfl

/-- An rgraph morphism preserves distinguished loop edges: $M(l_v) = l_{M(v)}$. -/
@[simp, grind =]
theorem mapRGraphEdge_distinguishedEdge {G H : RGraph.{u}} (M : G ⟶ H) (v : G) :
    mapRGraphEdge M (distinguishedEdge G v) = distinguishedEdge H (M.obj v) := by
  simp [mapRGraphEdge, distinguishedEdge]

/-- The identity rgraph morphism acts as the identity on `RGraphEdge G`. -/
@[simp, grind =]
theorem mapRGraphEdge_id (G : RGraph.{u}) (e : RGraphEdge G) :
    mapRGraphEdge (𝟙 G) e = e := rfl

/-- Composition of rgraph morphisms acts functorially on `RGraphEdge`. -/
@[simp, grind =]
theorem mapRGraphEdge_comp {G H K : RGraph.{u}} (M : G ⟶ H) (N : H ⟶ K) (e : RGraphEdge G) :
    mapRGraphEdge (M ≫ N) e = mapRGraphEdge N (mapRGraphEdge M e) := rfl

/-- The identity rgraph morphism `𝟙 G` fixes every vertex of `G`. -/
theorem rgraph_id_obj (G : RGraph.{u}) (v : G) : (𝟙 G : G ⟶ G).obj v = v := rfl

/-- The identity rgraph morphism `𝟙 G` fixes every edge of `G`. -/
theorem rgraph_id_map {G : RGraph.{u}} {x y : G} (e : x ⟶ y) :
    (𝟙 G : G ⟶ G).map e = e := rfl

/-- Composition of rgraph morphisms composes vertex maps pointwise. -/
theorem rgraph_comp_obj {G H K : RGraph.{u}} (M : G ⟶ H) (N : H ⟶ K) (v : G) :
    (M ≫ N).obj v = N.obj (M.obj v) := rfl

/-- Composition of rgraph morphisms composes edge maps pointwise. -/
theorem rgraph_comp_map {G H K : RGraph.{u}} (M : G ⟶ H) (N : H ⟶ K) {x y : G} (e : x ⟶ y) :
    (M ≫ N).map e = N.map (M.map e) := rfl

/-- The category `RGraph.{u}` viewed as an rgraph in `ReflQuiv.{u, u + 1}`, with rgraphs as
vertices, rgraph morphisms as directed edges, and identity morphisms as distinguished loops. -/
@[expose, nolint defsWithUnderscore]
def rgraphAsRGraph : CategoryTheory.ReflQuiv.{u, u + 1} :=
  CategoryTheory.ReflQuiv.of RGraph.{u}

/-- Definitional unfolding of `rgraphAsRGraph`. -/
theorem rgraphAsRGraph_def :
    rgraphAsRGraph.{u} = CategoryTheory.ReflQuiv.of RGraph.{u} := rfl

/-- The vertices of `rgraphAsRGraph` are the objects of `RGraph.{u}`. -/
theorem rgraphAsRGraph_coe : (rgraphAsRGraph.{u} : Type (u + 1)) = RGraph.{u} := rfl

/-- The directed edges from `G` to `H` in `rgraphAsRGraph` are the rgraph morphisms `G ⟶ H`. -/
theorem rgraphAsRGraph_hom (G H : RGraph.{u}) :
    rgraphAsRGraph.{u}.str.Hom G H = (G ⟶ H) := rfl

/-- The distinguished loop `𝟙rq G` at `G` in `rgraphAsRGraph` is the identity morphism `𝟙 G`. -/
theorem rgraphAsRGraph_id (G : RGraph.{u}) :
    (𝟙rq (G : rgraphAsRGraph.{u})) = 𝟙 G := rfl

/-! ### 2. Terminal and Initial Objects, Global Elements, and Walking Edge -/

/-- The terminal rgraph $1$, having a single vertex `!₁` (`bangOne`) and a single edge given by its
distinguished loop. -/
@[expose]
def terminalRGraph : RGraph.{u} :=
  ⟨ULift.{u} Unit, { Hom := fun _ _ ↦ PUnit.{u + 1}, id := fun _ ↦ PUnit.unit }⟩

/-- The unique vertex $!_1$ of `terminalRGraph`. -/
@[expose, nolint defsWithUnderscore]
def bangOne : terminalRGraph.{u} := ULift.up ()

/-- `terminalRGraph` has `bangOne` as its unique vertex. -/
scoped instance instUniqueTerminalRGraphVert : Unique terminalRGraph.{u} where
  default := bangOne
  uniq v := by rcases v with ⟨⟨⟩⟩; rfl

/-- Between any two vertices of `terminalRGraph` there is a unique directed edge. -/
scoped instance instUniqueTerminalRGraphHom (x y : terminalRGraph.{u}) : Unique (x ⟶ y) where
  default := PUnit.unit
  uniq e := by rcases e with ⟨⟩; rfl

/-- The canonical rgraph morphism $!_G : G \to 1$ from `G` into `terminalRGraph`. -/
@[expose]
def terminalFrom (G : RGraph.{u}) : G ⟶ terminalRGraph.{u} where
  obj _ := bangOne
  map _ := PUnit.unit
  map_id _ := rfl

/-- `terminalFrom G` sends every vertex of `G` to `bangOne`. -/
@[simp, grind =]
theorem terminalFrom_obj (G : RGraph.{u}) (v : G) :
    (terminalFrom G).obj v = bangOne := rfl

/-- Every rgraph `G` admits a unique rgraph morphism into `terminalRGraph`, namely
`terminalFrom G`. -/
scoped instance instUniqueToTerminalRGraph (G : RGraph.{u}) :
    Unique (G ⟶ terminalRGraph.{u}) where
  default := terminalFrom G
  uniq M := ReflPrefunctor.ext'
    (fun v ↦ Unique.eq_default (M.obj v))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Explicit limit witness confirming that `terminalRGraph` is a terminal object of `RGraph.{u}`. -/
@[expose, nolint defsWithUnderscore]
def isTerminalTerminalRGraph : CategoryTheory.Limits.IsTerminal terminalRGraph.{u} :=
  CategoryTheory.Limits.IsTerminal.ofUnique terminalRGraph.{u}

/-- The empty rgraph $0$, having no vertices and no edges. -/
@[expose, nolint defsWithUnderscore]
def emptyRGraph : RGraph.{u} :=
  ⟨PEmpty.{u + 1}, { Hom := fun x _ ↦ PEmpty.elim x, id := fun x ↦ PEmpty.elim x }⟩

/-- `emptyRGraph` has an empty vertex type. -/
scoped instance instIsEmptyEmptyRGraph : IsEmpty emptyRGraph.{u} :=
  ⟨fun x ↦ PEmpty.elim x⟩

/-- Canonical rgraph morphism from `emptyRGraph` into any rgraph `G`. -/
@[expose, nolint defsWithUnderscore]
def emptyTo (G : RGraph.{u}) : emptyRGraph.{u} ⟶ G where
  obj x := PEmpty.elim x
  map {x _} _ := PEmpty.elim x
  map_id x := PEmpty.elim x

/-- Every rgraph `G` receives a unique morphism from `emptyRGraph`. -/
scoped instance instUniqueFromEmptyRGraph (G : RGraph.{u}) :
    Unique (emptyRGraph.{u} ⟶ G) where
  default := emptyTo G
  uniq _ := ReflPrefunctor.ext' (fun x ↦ PEmpty.elim x) (fun x _ _ ↦ PEmpty.elim x)

/-- Explicit colimit witness confirming that `emptyRGraph` is an initial object of `RGraph.{u}`. -/
@[expose, nolint defsWithUnderscore]
def isInitialEmptyRGraph : CategoryTheory.Limits.IsInitial emptyRGraph.{u} :=
  CategoryTheory.Limits.IsInitial.ofUnique emptyRGraph.{u}

/-- The global element `1 ⟶ G` corresponding to a vertex `v : G`, sending `bangOne` to `v` and the
unique loop of `1` to `𝟙rq v`. -/
@[expose, nolint defsWithUnderscore]
def globalElementOfVertex {G : RGraph.{u}} (v : G) : terminalRGraph.{u} ⟶ G where
  obj _ := v
  map _ := 𝟙rq v
  map_id _ := rfl

/-- Evaluating `globalElementOfVertex v` at `bangOne` recovers `v`. -/
@[simp, grind =]
theorem globalElementOfVertex_obj {G : RGraph.{u}} (v : G) (x : terminalRGraph.{u}) :
    (globalElementOfVertex v).obj x = v := rfl

/-- Evaluating `globalElementOfVertex v` on any edge of `terminalRGraph` yields `𝟙rq v`. -/
@[simp, grind =]
theorem globalElementOfVertex_map {G : RGraph.{u}} (v : G) {x y : terminalRGraph.{u}}
    (e : x ⟶ y) : (globalElementOfVertex v).map e = 𝟙rq v := rfl

/-- Postcomposing `globalElementOfVertex v` with a morphism `M : G ⟶ H` yields
`globalElementOfVertex (M.obj v)`. -/
@[simp, grind =]
theorem globalElementOfVertex_comp {G H : RGraph.{u}} (v : G) (M : G ⟶ H) :
    globalElementOfVertex v ≫ M = globalElementOfVertex (M.obj v) :=
  ReflPrefunctor.ext' (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [globalElementOfVertex])

/-- Canonical equivalence `(terminalRGraph ⟶ G) ≃ G` identifying global elements from the chosen
terminal rgraph with vertices of `G`. -/
@[expose, nolint defsWithUnderscore]
def globalElementEquiv (G : RGraph.{u}) : (terminalRGraph.{u} ⟶ G) ≃ G where
  toFun f := f.obj bangOne
  invFun := globalElementOfVertex
  left_inv f := ReflPrefunctor.ext'
    (fun x ↦ by obtain rfl : x = bangOne := Subsingleton.elim x bangOne; rfl)
    (fun x y e ↦ by
      obtain rfl : x = bangOne := Subsingleton.elim x bangOne
      obtain rfl : y = bangOne := Subsingleton.elim y bangOne
      obtain rfl : e = 𝟙rq bangOne := Subsingleton.elim e (𝟙rq bangOne)
      simp [globalElementOfVertex])
  right_inv _ := rfl

/-- Applying `globalElementEquiv G` evaluates a global element at `bangOne`. -/
@[simp, grind =]
theorem globalElementEquiv_apply (G : RGraph.{u}) (f : terminalRGraph.{u} ⟶ G) :
    globalElementEquiv G f = f.obj bangOne := rfl

/-- The inverse of `globalElementEquiv G` sends `v : G` to `globalElementOfVertex v`. -/
@[simp, grind =]
theorem globalElementEquiv_symm_apply (G : RGraph.{u}) (v : G) :
    (globalElementEquiv G).symm v = globalElementOfVertex v := rfl

/-- Terminal-agnostic global-element equivalence `(T ⟶ G) ≃ G` for any terminal rgraph `T`. -/
@[expose, nolint defsWithUnderscore]
def globalElementEquivOfIsTerminal {T : RGraph.{u}} (hT : CategoryTheory.Limits.IsTerminal T)
    (G : RGraph.{u}) : (T ⟶ G) ≃ G :=
  (Iso.homCongr (hT.uniqueUpToIso isTerminalTerminalRGraph) (Iso.refl G)).trans
    (globalElementEquiv G)

/-- Hom-type family for the walking-edge rgraph $E$: a single loop on each of the two vertices and
a single directed edge from `false` (`sVert`) to `true` (`tVert`). -/
@[expose, nolint defsWithUnderscore]
def walkingEdgeHom : ULift.{u} Bool → ULift.{u} Bool → Type u
  | ⟨false⟩, ⟨false⟩ | ⟨true⟩, ⟨true⟩ | ⟨false⟩, ⟨true⟩ => PUnit.{u + 1}
  | ⟨true⟩, ⟨false⟩ => PEmpty.{u + 1}

/-- The walking-edge rgraph $E$, having two distinct vertices `sVert` and `tVert`, their
distinguished loops, and a single non-loop edge `edgeOneE : sVert ⟶ tVert`. -/
@[expose, nolint defsWithUnderscore]
def walkingEdgeRGraph : RGraph.{u} :=
  ⟨ULift.{u} Bool, { Hom := walkingEdgeHom, id := fun | ⟨false⟩ | ⟨true⟩ => PUnit.unit }⟩

/-- The source vertex $\mathcal{s}$ of `walkingEdgeRGraph`. -/
@[expose, nolint defsWithUnderscore]
def sVert : walkingEdgeRGraph.{u} := ULift.up false

/-- The target vertex $\mathcal{t}$ of `walkingEdgeRGraph`. -/
@[expose, nolint defsWithUnderscore]
def tVert : walkingEdgeRGraph.{u} := ULift.up true

/-- The vertices `sVert` and `tVert` of `walkingEdgeRGraph` are distinct. -/
theorem sVert_ne_tVert : (sVert.{u} : walkingEdgeRGraph.{u}) ≠ tVert.{u} :=
  fun h ↦ Bool.noConfusion (ULift.up.inj h)

/-- Every vertex of `walkingEdgeRGraph` is either `sVert` or `tVert`. -/
theorem walkingEdgeRGraph_vert_cases (v : walkingEdgeRGraph.{u}) :
    v = sVert ∨ v = tVert := by
  rcases v with ⟨false | true⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The unique non-loop directed edge $1_E : \mathcal{s} \to \mathcal{t}$ in `walkingEdgeRGraph`. -/
@[expose, nolint defsWithUnderscore]
def edgeOneE : (sVert.{u} ⟶ tVert.{u}) := PUnit.unit

/-- `sVert ⟶ sVert` in `walkingEdgeRGraph` consists solely of `𝟙rq sVert`. -/
scoped instance instUniqueWalkingEdgeSS : Unique (sVert.{u} ⟶ sVert.{u}) where
  default := 𝟙rq sVert
  uniq e := by rcases e with ⟨⟩; rfl

/-- `tVert ⟶ tVert` in `walkingEdgeRGraph` consists solely of `𝟙rq tVert`. -/
scoped instance instUniqueWalkingEdgeTT : Unique (tVert.{u} ⟶ tVert.{u}) where
  default := 𝟙rq tVert
  uniq e := by rcases e with ⟨⟩; rfl

/-- `sVert ⟶ tVert` in `walkingEdgeRGraph` consists solely of `edgeOneE`. -/
scoped instance instUniqueWalkingEdgeST : Unique (sVert.{u} ⟶ tVert.{u}) where
  default := edgeOneE
  uniq e := by rcases e with ⟨⟩; rfl

/-- There is no directed edge from `tVert` to `sVert` in `walkingEdgeRGraph`. -/
scoped instance instIsEmptyWalkingEdgeTS : IsEmpty (tVert.{u} ⟶ sVert.{u}) :=
  ⟨fun e ↦ PEmpty.elim e⟩

/-- Construct an rgraph morphism `walkingEdgeRGraph ⟶ G` sending `edgeOneE` to `e`. -/
@[expose, nolint defsWithUnderscore]
def homOfRGraphEdge {G : RGraph.{u}} (e : RGraphEdge G) : walkingEdgeRGraph.{u} ⟶ G where
  obj | ⟨false⟩ => e.1 | ⟨true⟩ => e.2.1
  map {a b} φ :=
    match a, b, φ with
    | ⟨false⟩, ⟨false⟩, PUnit.unit => 𝟙rq e.1
    | ⟨true⟩, ⟨true⟩, PUnit.unit => 𝟙rq e.2.1
    | ⟨false⟩, ⟨true⟩, PUnit.unit => e.2.2
    | ⟨true⟩, ⟨false⟩, φ => PEmpty.elim φ
  map_id | ⟨false⟩ | ⟨true⟩ => rfl

/-- Canonical equivalence `(walkingEdgeRGraph ⟶ G) ≃ RGraphEdge G` sending `f` to the image of
`edgeOneE`, confirming that every edge of `G` is represented by a unique morphism from $E$. -/
@[expose, nolint defsWithUnderscore]
def walkingEdgeHomEquiv (G : RGraph.{u}) : (walkingEdgeRGraph.{u} ⟶ G) ≃ RGraphEdge G where
  toFun f := ⟨f.obj sVert, f.obj tVert, f.map edgeOneE⟩
  invFun := homOfRGraphEdge
  left_inv f := ReflPrefunctor.ext'
    (fun v ↦ by rcases v with ⟨false | true⟩ <;> rfl)
    (fun a b φ ↦ by
      rcases a with ⟨false | true⟩ <;> rcases b with ⟨false | true⟩
      · rcases φ with ⟨⟩; exact (f.map_id sVert).symm
      · rcases φ with ⟨⟩; rfl
      · exact PEmpty.elim φ
      · rcases φ with ⟨⟩; exact (f.map_id tVert).symm)
  right_inv := by rintro ⟨a, b, φ⟩; rfl

/-- Evaluating `walkingEdgeHomEquiv G` on `f` extracts
`⟨f.obj sVert, f.obj tVert, f.map edgeOneE⟩`. -/
@[simp, grind =]
theorem walkingEdgeHomEquiv_apply (G : RGraph.{u}) (f : walkingEdgeRGraph.{u} ⟶ G) :
    walkingEdgeHomEquiv G f = ⟨f.obj sVert, f.obj tVert, f.map edgeOneE⟩ := rfl

/-- The morphism `(walkingEdgeHomEquiv G).symm e` maps `sVert` to `e.src`. -/
@[simp, grind =]
theorem walkingEdgeHomEquiv_symm_obj_sVert (G : RGraph.{u}) (e : RGraphEdge G) :
    ((walkingEdgeHomEquiv G).symm e).obj sVert = e.src := rfl

/-- The morphism `(walkingEdgeHomEquiv G).symm e` maps `tVert` to `e.tgt`. -/
@[simp, grind =]
theorem walkingEdgeHomEquiv_symm_obj_tVert (G : RGraph.{u}) (e : RGraphEdge G) :
    ((walkingEdgeHomEquiv G).symm e).obj tVert = e.tgt := rfl

/-- Postcomposing a morphism `f : walkingEdgeRGraph ⟶ G` with `M : G ⟶ H` corresponds under
`walkingEdgeHomEquiv` to `mapRGraphEdge M`. -/
theorem walkingEdgeHomEquiv_comp {G H : RGraph.{u}} (f : walkingEdgeRGraph.{u} ⟶ G) (M : G ⟶ H) :
    walkingEdgeHomEquiv H (f ≫ M) = mapRGraphEdge M (walkingEdgeHomEquiv G f) := rfl

/-! ### 3. Complete, Tournament, and Discrete RGraphs and Choice for Discrete Graphs -/

/-- An rgraph `G` is *complete* if for every ordered pair of vertices `(x, y)` there is a unique
directed edge `x ⟶ y`. -/
def IsComplete (G : RGraph.{u}) : Prop :=
  ∀ x y : G, Nonempty (Unique (x ⟶ y))

/-- Definitional unfolding of `IsComplete G`. -/
theorem isComplete_def (G : RGraph.{u}) :
    IsComplete G ↔ ∀ x y : G, Nonempty (Unique (x ⟶ y)) := Iff.rfl

private theorem rgraphEdge_eq_of_homOfEq {G : RGraph.{u}} {a x b y : G}
    (φ : a ⟶ b) (ψ : x ⟶ y) (ha : a = x) (hb : b = y) (hφ : Quiver.homOfEq φ ha hb = ψ) :
    (⟨a, b, φ⟩ : RGraphEdge G) = ⟨x, y, ψ⟩ := by
  subst ha hb; exact congrArg (fun η ↦ (⟨a, b, η⟩ : RGraphEdge G)) hφ

/-- An rgraph `G` is complete if and only if for every ordered pair of vertices `(x, y)` there is a
unique morphism `e : walkingEdgeRGraph ⟶ G` with `e.obj sVert = x` and `e.obj tVert = y`. -/
theorem isComplete_iff_unique_walkingEdgeHom (G : RGraph.{u}) :
    IsComplete G ↔
      ∀ x y : G, ∃! e : walkingEdgeRGraph.{u} ⟶ G, e.obj sVert = x ∧ e.obj tVert = y := by
  constructor
  · intro hC x y
    obtain ⟨u_xy⟩ := hC x y
    refine ⟨(walkingEdgeHomEquiv G).symm ⟨x, y, u_xy.default⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro e ⟨hx, hy⟩
    apply (walkingEdgeHomEquiv G).injective
    exact (rgraphEdge_eq_of_homOfEq (e.map edgeOneE) u_xy.default hx hy (u_xy.uniq _)).trans
      (Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm
  · intro hE x y
    obtain ⟨e₀, ⟨hx₀, hy₀⟩, huniq⟩ := hE x y
    refine ⟨{ default := Quiver.homOfEq (e₀.map edgeOneE) hx₀ hy₀, uniq := fun φ ↦ ?_ }⟩
    have heq := huniq ((walkingEdgeHomEquiv G).symm ⟨x, y, φ⟩) ⟨rfl, rfl⟩
    exact sigma_homOfEq_eq φ (e₀.map edgeOneE) hx₀ hy₀
      ((Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm.trans
        (congrArg (walkingEdgeHomEquiv G) heq))

/-- An rgraph `G` is a *tournament* if for every pair of vertices `x` and `y` there is a unique
morphism `e : walkingEdgeRGraph ⟶ G` connecting `x` and `y` in either direction. -/
def IsTournament (G : RGraph.{u}) : Prop :=
  ∀ x y : G, ∃! e : walkingEdgeRGraph.{u} ⟶ G,
    (e.obj sVert = x ∧ e.obj tVert = y) ∨ (e.obj sVert = y ∧ e.obj tVert = x)

/-- Definitional unfolding of `IsTournament G`. -/
theorem isTournament_def (G : RGraph.{u}) :
    IsTournament G ↔ ∀ x y : G, ∃! e : walkingEdgeRGraph.{u} ⟶ G,
      (e.obj sVert = x ∧ e.obj tVert = y) ∨ (e.obj sVert = y ∧ e.obj tVert = x) := Iff.rfl

/-- Characterization of tournament rgraphs in terms of hom-types: every vertex has only its
distinguished loop (`Subsingleton (v ⟶ v)`), and any two distinct vertices have a unique edge in
one direction and no edge in the reverse direction. -/
theorem isTournament_iff (G : RGraph.{u}) :
    IsTournament G ↔
      (∀ v : G, Subsingleton (v ⟶ v)) ∧
        ∀ x y : G, x ≠ y →
          (Nonempty (Unique (x ⟶ y)) ∧ IsEmpty (y ⟶ x)) ∨
            (IsEmpty (x ⟶ y) ∧ Nonempty (Unique (y ⟶ x))) := by
  constructor
  · intro hT
    refine ⟨fun v ↦ ⟨fun φ₁ φ₂ ↦ ?_⟩, fun x y hxy ↦ ?_⟩
    · obtain ⟨e₀, _, huniq⟩ := hT v v
      have h₁ := huniq ((walkingEdgeHomEquiv G).symm ⟨v, v, φ₁⟩) (Or.inl ⟨rfl, rfl⟩)
      have h₂ := huniq ((walkingEdgeHomEquiv G).symm ⟨v, v, φ₂⟩) (Or.inl ⟨rfl, rfl⟩)
      exact sigma_homOfEq_eq φ₁ φ₂ rfl rfl
        ((Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm.trans <|
          (congrArg (walkingEdgeHomEquiv G) (h₁.trans h₂.symm)).trans
            (Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _))
    · obtain ⟨e₀, he₀, huniq⟩ := hT x y
      rcases he₀ with ⟨hx₀, hy₀⟩ | ⟨hy₀, hx₀⟩
      · left
        refine ⟨⟨{ default := Quiver.homOfEq (e₀.map edgeOneE) hx₀ hy₀, uniq := fun φ ↦ ?_ }⟩,
          ⟨fun ψ ↦ ?_⟩⟩
        · have heq := huniq ((walkingEdgeHomEquiv G).symm ⟨x, y, φ⟩) (Or.inl ⟨rfl, rfl⟩)
          exact sigma_homOfEq_eq φ (e₀.map edgeOneE) hx₀ hy₀
            ((Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm.trans
              (congrArg (walkingEdgeHomEquiv G) heq))
        · have heq := huniq ((walkingEdgeHomEquiv G).symm ⟨y, x, ψ⟩) (Or.inr ⟨rfl, rfl⟩)
          exact hxy (hx₀.symm.trans (ReflPrefunctor.congr_obj heq sVert).symm)
      · right
        refine ⟨⟨fun φ ↦ ?_⟩,
          ⟨{ default := Quiver.homOfEq (e₀.map edgeOneE) hy₀ hx₀, uniq := fun ψ ↦ ?_ }⟩⟩
        · have heq := huniq ((walkingEdgeHomEquiv G).symm ⟨x, y, φ⟩) (Or.inl ⟨rfl, rfl⟩)
          exact hxy ((ReflPrefunctor.congr_obj heq sVert).trans hy₀)
        · have heq := huniq ((walkingEdgeHomEquiv G).symm ⟨y, x, ψ⟩) (Or.inr ⟨rfl, rfl⟩)
          exact sigma_homOfEq_eq ψ (e₀.map edgeOneE) hy₀ hx₀
            ((Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm.trans
              (congrArg (walkingEdgeHomEquiv G) heq))
  · rintro ⟨hloop, hdist⟩ x y
    by_cases hxy : x = y
    · subst hxy
      refine ⟨(walkingEdgeHomEquiv G).symm ⟨x, x, 𝟙rq x⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro e (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
        exact (walkingEdgeHomEquiv G).injective
          ((rgraphEdge_eq_of_homOfEq (e.map edgeOneE) (𝟙rq x) hx hy
            (@Subsingleton.elim _ (hloop x) _ _)).trans
            (Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm)
    · rcases hdist x y hxy with ⟨⟨u_xy⟩, hempty_yx⟩ | ⟨hempty_xy, ⟨u_yx⟩⟩
      · refine ⟨(walkingEdgeHomEquiv G).symm ⟨x, y, u_xy.default⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
        rintro e (⟨hx, hy⟩ | ⟨hy, hx⟩)
        · exact (walkingEdgeHomEquiv G).injective
            ((rgraphEdge_eq_of_homOfEq (e.map edgeOneE) u_xy.default hx hy (u_xy.uniq _)).trans
              (Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm)
        · exact hempty_yx.elim (Quiver.homOfEq (e.map edgeOneE) hy hx)
      · refine ⟨(walkingEdgeHomEquiv G).symm ⟨y, x, u_yx.default⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
        rintro e (⟨hx, hy⟩ | ⟨hy, hx⟩)
        · exact hempty_xy.elim (Quiver.homOfEq (e.map edgeOneE) hx hy)
        · exact (walkingEdgeHomEquiv G).injective
            ((rgraphEdge_eq_of_homOfEq (e.map edgeOneE) u_yx.default hy hx (u_yx.uniq _)).trans
              (Equiv.apply_symm_apply (walkingEdgeHomEquiv G) _).symm)

/-- An rgraph `G` is *discrete* if every directed edge of `G` is the distinguished loop edge at its
source vertex. -/
def IsDiscrete (G : RGraph.{u}) : Prop :=
  ∀ ⦃x y : G⦄ (e : x ⟶ y), ∃ h : x = y, e = Quiver.homOfEq (𝟙rq x) rfl h

/-- Definitional unfolding of `IsDiscrete G`. -/
theorem isDiscrete_def (G : RGraph.{u}) :
    IsDiscrete G ↔ ∀ ⦃x y : G⦄ (e : x ⟶ y), ∃ h : x = y, e = Quiver.homOfEq (𝟙rq x) rfl h :=
  Iff.rfl

/-- Any edge in a discrete rgraph has equal source and target vertices. -/
theorem IsDiscrete.eq_of_hom {G : RGraph.{u}} (hG : IsDiscrete G) {x y : G} (e : x ⟶ y) :
    x = y := (hG e).1

/-- Every hom-type `x ⟶ y` of a discrete rgraph is a subsingleton. -/
theorem IsDiscrete.subsingleton_hom {G : RGraph.{u}} (hG : IsDiscrete G) (x y : G) :
    Subsingleton (x ⟶ y) :=
  ⟨fun e₁ e₂ ↦ by obtain ⟨rfl, rfl⟩ := hG e₁; obtain ⟨h, rfl⟩ := hG e₂; rfl⟩

/-- An rgraph `G` is discrete if and only if its only edges are the distinguished loop edges for
its vertices. -/
theorem isDiscrete_iff_eq_distinguishedEdge (G : RGraph.{u}) :
    IsDiscrete G ↔ ∀ e : RGraphEdge G, ∃ v : G, e = distinguishedEdge G v := by
  constructor
  · intro hG ⟨x, y, e⟩
    obtain ⟨rfl, rfl⟩ := hG e
    exact ⟨x, rfl⟩
  · intro h x y e
    obtain ⟨v, hv⟩ := h ⟨x, y, e⟩
    have hx : x = v := congrArg RGraphEdge.src hv
    have hy : y = v := congrArg RGraphEdge.tgt hv
    subst hx hy
    exact ⟨rfl, sigma_homOfEq_eq e (𝟙rq y) rfl rfl hv⟩

/-- The 2-vertex discrete rgraph having two distinct vertices and only their distinguished loop
edges. -/
def discreteTwoRGraph : RGraph.{u} :=
  ⟨ULift.{u} Bool,
    { Hom := fun x y ↦ ULift.{u} (PLift (x = y)), id := fun _ ↦ ULift.up ⟨rfl⟩ }⟩

/-- The 2-vertex rgraph `discreteTwoRGraph` is discrete. -/
theorem isDiscrete_discreteTwoRGraph : IsDiscrete discreteTwoRGraph.{u} :=
  fun _ _ ⟨⟨rfl⟩⟩ ↦ ⟨rfl, rfl⟩

/-- The 2-vertex discrete rgraph `discreteTwoRGraph` is not complete because it has no edges
between its two distinct vertices. -/
theorem not_isComplete_discreteTwoRGraph : ¬ IsComplete discreteTwoRGraph.{u} :=
  fun hC ↦
    Bool.noConfusion (ULift.up.inj (hC (ULift.up false) (ULift.up true)).some.default.down.down)

/-- The terminal rgraph $1$ is complete. -/
theorem isComplete_terminalRGraph : IsComplete terminalRGraph.{u} :=
  fun x y ↦ ⟨inferInstanceAs (Unique (x ⟶ y))⟩

/-- The terminal rgraph $1$ is a tournament. -/
theorem isTournament_terminalRGraph : IsTournament terminalRGraph.{u} := by
  rw [isTournament_iff]
  exact ⟨fun _ ↦ inferInstance, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩

/-- The terminal rgraph $1$ is discrete. -/
theorem isDiscrete_terminalRGraph : IsDiscrete terminalRGraph.{u} :=
  fun x y e ↦ ⟨Subsingleton.elim x y, Subsingleton.elim e _⟩

/-- The empty rgraph $0$ is discrete. -/
theorem isDiscrete_emptyRGraph : IsDiscrete emptyRGraph.{u} :=
  fun x _ _ ↦ PEmpty.elim x

/-- The walking-edge rgraph $E$ is a tournament. -/
theorem isTournament_walkingEdgeRGraph : IsTournament walkingEdgeRGraph.{u} := by
  rw [isTournament_iff]
  refine ⟨fun v ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases walkingEdgeRGraph_vert_cases v with rfl | rfl <;> infer_instance
  · rcases walkingEdgeRGraph_vert_cases x with rfl | rfl <;>
      rcases walkingEdgeRGraph_vert_cases y with rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl ⟨⟨inferInstance⟩, inferInstance⟩
    · exact Or.inr ⟨inferInstance, ⟨inferInstance⟩⟩
    · exact (hxy rfl).elim

/-- The walking-edge rgraph $E$ is not complete because `tVert ⟶ sVert` is empty. -/
theorem not_isComplete_walkingEdgeRGraph : ¬ IsComplete walkingEdgeRGraph.{u} :=
  fun hC ↦ IsEmpty.false (hC tVert sVert).some.default

/-- The walking-edge rgraph $E$ is not discrete because `edgeOneE` connects `sVert ≠ tVert`. -/
theorem not_isDiscrete_walkingEdgeRGraph : ¬ IsDiscrete walkingEdgeRGraph.{u} :=
  fun hD ↦ sVert_ne_tVert (hD.eq_of_hom edgeOneE)

/-- Sharp form of choice for morphisms into discrete rgraphs: if `D` is discrete and
`Nonempty D → Nonempty G`, then every rgraph morphism `f : G ⟶ D` admits a generalized inverse
`h : D ⟶ G` satisfying `f ≫ h ≫ f = f`. -/
theorem axiomOfChoiceForDiscrete_of_imp {G D : RGraph.{u}}
    (hGD : Nonempty D → Nonempty G) (hD : IsDiscrete D) (f : G ⟶ D) :
    ∃ h : D ⟶ G, f ≫ h ≫ f = f := by
  classical
  let hObj : D → G := fun d ↦
    if hd : ∃ x : G, f.obj x = d then hd.choose else (hGD ⟨d⟩).some
  let h : D ⟶ G :=
    { obj := hObj
      map := fun e ↦ Quiver.homOfEq (𝟙rq (hObj _)) rfl (congrArg hObj (hD.eq_of_hom e))
      map_id := fun d ↦ homOfEq_eq_self (𝟙rq (hObj d)) rfl (congrArg hObj (hD.eq_of_hom (𝟙rq d))) }
  refine ⟨h, ReflPrefunctor.ext' (fun x ↦ ?_) (fun _ _ _ ↦ ?_)⟩
  · change f.obj (if hd : ∃ y : G, f.obj y = f.obj x then hd.choose else (hGD ⟨f.obj x⟩).some) =
      f.obj x
    split_ifs with hd
    · exact hd.choose_spec
    · exact (hd ⟨x, rfl⟩).elim
  · exact @Subsingleton.elim _ (hD.subsingleton_hom _ _) _ _

/-- Choice for morphisms into discrete rgraphs from any nonempty domain `G`: for every morphism
`f : G ⟶ D` into a discrete rgraph `D`, there exists `h : D ⟶ G` with `f ≫ h ≫ f = f`. -/
theorem axiomOfChoiceForDiscrete {G D : RGraph.{u}} [Nonempty G]
    (hD : IsDiscrete D) (f : G ⟶ D) :
    ∃ h : D ⟶ G, f ≫ h ≫ f = f :=
  axiomOfChoiceForDiscrete_of_imp (fun _ ↦ inferInstance) hD f

/-- Counterexample showing the necessity of domain nonemptiness for choice into discrete rgraphs:
`terminalRGraph` is discrete, yet the unique morphism `emptyRGraph ⟶ terminalRGraph` admits no
morphism `terminalRGraph ⟶ emptyRGraph`. -/
theorem not_axiomOfChoiceForDiscrete_emptyRGraph :
    IsDiscrete terminalRGraph.{u} ∧
      ∃ f : emptyRGraph.{u} ⟶ terminalRGraph.{u},
        ¬ ∃ h : terminalRGraph.{u} ⟶ emptyRGraph.{u}, f ≫ h ≫ f = f :=
  ⟨isDiscrete_terminalRGraph, terminalFrom emptyRGraph.{u},
    fun ⟨h, _⟩ ↦ PEmpty.elim (h.obj bangOne)⟩

/-- Exact necessary-and-sufficient condition for choice into a discrete rgraph `D`: every morphism
`f : G ⟶ D` admits a generalized inverse `h : D ⟶ G` with `f ≫ h ≫ f = f` if and only if
`Nonempty D → Nonempty G`. -/
theorem axiomOfChoiceForDiscrete_iff {G D : RGraph.{u}} (hD : IsDiscrete D) :
    (∀ f : G ⟶ D, ∃ h : D ⟶ G, f ≫ h ≫ f = f) ↔ (Nonempty D → Nonempty G) := by
  refine ⟨fun hAC ⟨d₀⟩ ↦ ?_, fun hGD f ↦ axiomOfChoiceForDiscrete_of_imp hGD hD f⟩
  obtain ⟨h, _⟩ := hAC { obj := fun _ ↦ d₀, map := fun _ ↦ 𝟙rq d₀, map_id := fun _ ↦ rfl }
  exact ⟨h.obj d₀⟩

/-! ### 4. Small Products, Binary Products, Equalizers, and Limits -/

/-- Explicit indexed product $\prod_{i : \iota} F(i)$ of a family of rgraphs `F : ι → RGraph.{u}`
with coordinatewise vertices and coordinatewise directed edges. -/
@[expose, nolint defsWithUnderscore]
def piRGraph {ι : Type u} (F : ι → RGraph.{u}) : RGraph.{u} :=
  ⟨∀ i : ι, F i, { Hom := fun x y ↦ ∀ i : ι, x i ⟶ y i, id := fun x i ↦ 𝟙rq (x i) }⟩

private theorem piRGraph_homOfEq_apply {ι : Type u} {F : ι → RGraph.{u}}
    {x x' y y' : piRGraph F} (η : x ⟶ y) (hx : x = x') (hy : y = y') (i : ι) :
    (Quiver.homOfEq η hx hy) i = Quiver.homOfEq (η i) (congrFun hx i) (congrFun hy i) := by
  subst hx hy; rfl

/-- Coordinate projection `piRGraph F ⟶ F i` onto the `i`-th factor. -/
@[expose, nolint defsWithUnderscore]
def piProj {ι : Type u} (F : ι → RGraph.{u}) (i : ι) : piRGraph F ⟶ F i where
  obj x := x i
  map e := e i
  map_id _ := rfl

/-- Universal lift of a family of morphisms `g : ∀ i, W ⟶ F i` into `piRGraph F`. -/
@[expose, nolint defsWithUnderscore]
def piLift {ι : Type u} {F : ι → RGraph.{u}} {W : RGraph.{u}}
    (g : ∀ i : ι, W ⟶ F i) : W ⟶ piRGraph F where
  obj w i := (g i).obj w
  map e i := (g i).map e
  map_id w := funext fun i ↦ (g i).map_id w

/-- Composing `piLift g` with `piProj F i` recovers `g i`. -/
@[simp, grind =]
theorem piLift_piProj {ι : Type u} {F : ι → RGraph.{u}} {W : RGraph.{u}}
    (g : ∀ i : ι, W ⟶ F i) (i : ι) :
    piLift g ≫ piProj F i = g i := rfl

/-- Joint extensionality of morphisms into `piRGraph F` along coordinate projections. -/
theorem piRGraph_hom_ext {ι : Type u} {F : ι → RGraph.{u}} {W : RGraph.{u}}
    {m₁ m₂ : W ⟶ piRGraph F} (h : ∀ i : ι, m₁ ≫ piProj F i = m₂ ≫ piProj F i) :
    m₁ = m₂ := by
  have h_obj : ∀ w : W, m₁.obj w = m₂.obj w :=
    fun w ↦ funext fun i ↦ ReflPrefunctor.congr_obj (h i) w
  refine ReflPrefunctor.ext' h_obj (fun x y e ↦ funext fun i ↦ ?_)
  exact ((Quiver.homOfEq_eq_iff _ _ _ _).mp (ReflPrefunctor.congr_hom (h i) e)).trans
    (piRGraph_homOfEq_apply (m₂.map e) (h_obj x).symm (h_obj y).symm i).symm

/-- Explicit product fan on `piRGraph F` with projections `piProj F`. -/
@[expose, nolint defsWithUnderscore]
def piFan {ι : Type u} (F : ι → RGraph.{u}) : Fan F :=
  Fan.mk (piRGraph F) (piProj F)

/-- Limit witness for `piFan F`. -/
@[expose, nolint defsWithUnderscore]
def isLimitPiFan {ι : Type u} (F : ι → RGraph.{u}) : IsLimit (piFan F) :=
  Fan.IsLimit.mk (piFan F) (fun s ↦ piLift s.proj) (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ piRGraph_hom_ext hm)

/-- The category `RGraph.{u}` has all `u`-small products. -/
scoped instance instHasProductsRGraph : CategoryTheory.Limits.HasProducts.{u} RGraph.{u} :=
  hasProducts_of_limit_fans (@piFan) (@isLimitPiFan)

/-- Named theorem confirming that `RGraph.{u}` has all small products. -/
theorem rgraph_hasProducts : CategoryTheory.Limits.HasProducts.{u} RGraph.{u} := inferInstance

/-- Explicit binary Cartesian product $G \times H$ of two rgraphs. -/
@[expose, nolint defsWithUnderscore]
def prodRGraph (G H : RGraph.{u}) : RGraph.{u} :=
  ⟨G × H, { Hom := fun x y ↦ (x.1 ⟶ y.1) × (x.2 ⟶ y.2), id := fun x ↦ (𝟙rq x.1, 𝟙rq x.2) }⟩

private theorem prodRGraph_homOfEq_fst {G H : RGraph.{u}}
    {x x' y y' : prodRGraph G H} (η : x ⟶ y) (hx : x = x') (hy : y = y') :
    (Quiver.homOfEq η hx hy).1 =
      Quiver.homOfEq η.1 (congrArg Prod.fst hx) (congrArg Prod.fst hy) := by
  subst hx hy; rfl

private theorem prodRGraph_homOfEq_snd {G H : RGraph.{u}}
    {x x' y y' : prodRGraph G H} (η : x ⟶ y) (hx : x = x') (hy : y = y') :
    (Quiver.homOfEq η hx hy).2 =
      Quiver.homOfEq η.2 (congrArg Prod.snd hx) (congrArg Prod.snd hy) := by
  subst hx hy; rfl

/-- First projection `prodRGraph G H ⟶ G`. -/
@[expose, nolint defsWithUnderscore]
def prodFst (G H : RGraph.{u}) : prodRGraph G H ⟶ G where
  obj := Prod.fst
  map := Prod.fst
  map_id _ := rfl

/-- Second projection `prodRGraph G H ⟶ H`. -/
@[expose, nolint defsWithUnderscore]
def prodSnd (G H : RGraph.{u}) : prodRGraph G H ⟶ H where
  obj := Prod.snd
  map := Prod.snd
  map_id _ := rfl

/-- Universal pairing morphism `W ⟶ prodRGraph G H` of `f : W ⟶ G` and `g : W ⟶ H`. -/
@[expose, nolint defsWithUnderscore]
def prodLift {W G H : RGraph.{u}} (f : W ⟶ G) (g : W ⟶ H) : W ⟶ prodRGraph G H where
  obj w := (f.obj w, g.obj w)
  map e := (f.map e, g.map e)
  map_id w := Prod.ext (f.map_id w) (g.map_id w)

/-- First projection of `prodLift f g` is `f`. -/
@[simp, grind =]
theorem prodLift_fst {W G H : RGraph.{u}} (f : W ⟶ G) (g : W ⟶ H) :
    prodLift f g ≫ prodFst G H = f := rfl

/-- Second projection of `prodLift f g` is `g`. -/
@[simp, grind =]
theorem prodLift_snd {W G H : RGraph.{u}} (f : W ⟶ G) (g : W ⟶ H) :
    prodLift f g ≫ prodSnd G H = g := rfl

/-- Extensionality for morphisms into `prodRGraph G H` via `prodFst` and `prodSnd`. -/
theorem prodRGraph_hom_ext {W G H : RGraph.{u}} {m₁ m₂ : W ⟶ prodRGraph G H}
    (h₁ : m₁ ≫ prodFst G H = m₂ ≫ prodFst G H)
    (h₂ : m₁ ≫ prodSnd G H = m₂ ≫ prodSnd G H) : m₁ = m₂ := by
  have h_obj : ∀ w : W, m₁.obj w = m₂.obj w :=
    fun w ↦ Prod.ext (ReflPrefunctor.congr_obj h₁ w) (ReflPrefunctor.congr_obj h₂ w)
  refine ReflPrefunctor.ext' h_obj (fun x y e ↦ Prod.ext ?_ ?_)
  · exact ((Quiver.homOfEq_eq_iff _ _ _ _).mp (ReflPrefunctor.congr_hom h₁ e)).trans
      (prodRGraph_homOfEq_fst (m₂.map e) (h_obj x).symm (h_obj y).symm).symm
  · exact ((Quiver.homOfEq_eq_iff _ _ _ _).mp (ReflPrefunctor.congr_hom h₂ e)).trans
      (prodRGraph_homOfEq_snd (m₂.map e) (h_obj x).symm (h_obj y).symm).symm

/-- Explicit binary product cone (`BinaryFan`) on `prodRGraph G H`. -/
@[expose, nolint defsWithUnderscore]
def prodBinaryFan (G H : RGraph.{u}) : BinaryFan G H :=
  BinaryFan.mk (prodFst G H) (prodSnd G H)

/-- Limit witness confirming that `prodBinaryFan G H` exhibits `prodRGraph G H` as the categorical
product of `G` and `H`. -/
@[expose, nolint defsWithUnderscore]
def isLimitProdBinaryFan (G H : RGraph.{u}) : IsLimit (prodBinaryFan G H) :=
  BinaryFan.IsLimit.mk (prodBinaryFan G H) (fun f g ↦ prodLift f g)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ hf hg ↦ prodRGraph_hom_ext hf hg)

/-- Non-degenerate witness of Principle 2.11 (`AxiomOfChoiceForDiscrete`) on the 4-vertex
non-discrete product rgraph `prodRGraph walkingEdgeRGraph discreteTwoRGraph` and the 2-vertex
discrete rgraph `discreteTwoRGraph`, with `f` surjective on vertices and `h` injective on
vertices. -/
theorem axiomOfChoiceForDiscrete_nondegenerate_witness :
    ∃ (f : prodRGraph walkingEdgeRGraph.{u} discreteTwoRGraph.{u} ⟶ discreteTwoRGraph.{u})
      (h : discreteTwoRGraph.{u} ⟶ prodRGraph walkingEdgeRGraph.{u} discreteTwoRGraph.{u}),
      Function.Surjective f.obj ∧ Function.Injective h.obj ∧ f ≫ h ≫ f = f := by
  let h : discreteTwoRGraph.{u} ⟶ prodRGraph walkingEdgeRGraph.{u} discreteTwoRGraph.{u} :=
    { obj := fun b ↦ (sVert, b)
      map := fun {b₁ b₂} e ↦ by
        rcases e with ⟨⟨rfl⟩⟩
        exact (𝟙rq sVert, ULift.up ⟨rfl⟩)
      map_id := fun _ ↦ rfl }
  refine ⟨prodSnd walkingEdgeRGraph.{u} discreteTwoRGraph.{u}, h,
    fun b ↦ ⟨(sVert, b), rfl⟩, fun _ _ hab ↦ congrArg Prod.snd hab,
    ReflPrefunctor.ext' (fun _ ↦ rfl) (fun {x y} e ↦ ?_)⟩
  rcases x with ⟨_, b₁⟩
  rcases y with ⟨_, b₂⟩
  rcases e with ⟨_, ⟨⟨h₂⟩⟩⟩
  dsimp at h₂
  subst h₂
  rfl

/-- Explicit equalizer rgraph of two parallel rgraph morphisms `f g : G ⟶ H`. -/
@[expose, nolint defsWithUnderscore]
def equalizerRGraph {G H : RGraph.{u}} (f g : G ⟶ H) : RGraph.{u} :=
  ⟨{ v : G // f.obj v = g.obj v },
    { Hom := fun x y ↦
        { e : x.1 ⟶ y.1 // f.map e = Quiver.homOfEq (g.map e) x.2.symm y.2.symm }
      id := fun x ↦ ⟨𝟙rq x.1, by simp⟩ }⟩

private theorem equalizerRGraph_homOfEq_val {G H : RGraph.{u}} {f g : G ⟶ H}
    {x x' y y' : equalizerRGraph f g} (η : x ⟶ y) (hx : x = x') (hy : y = y') :
    (Quiver.homOfEq η hx hy).1 =
      Quiver.homOfEq η.1 (congrArg Subtype.val hx) (congrArg Subtype.val hy) := by
  subst hx hy; rfl

/-- Canonical inclusion morphism `equalizerRGraph f g ⟶ G`. -/
@[expose, nolint defsWithUnderscore]
def equalizerIota {G H : RGraph.{u}} (f g : G ⟶ H) : equalizerRGraph f g ⟶ G where
  obj := Subtype.val
  map := Subtype.val
  map_id _ := rfl

/-- `equalizerIota f g` equalizes `f` and `g`. -/
theorem equalizerCondition {G H : RGraph.{u}} (f g : G ⟶ H) :
    equalizerIota f g ≫ f = equalizerIota f g ≫ g :=
  ReflPrefunctor.ext' (fun x ↦ x.2) (fun _ _ e ↦ e.2)

/-- Explicit equalizer fork for `f g : G ⟶ H` with apex `equalizerRGraph f g`. -/
@[expose, nolint defsWithUnderscore]
def equalizerFork {G H : RGraph.{u}} (f g : G ⟶ H) : Fork f g :=
  Fork.ofι (equalizerIota f g) (equalizerCondition f g)

/-- Universal lift of a fork `s : Fork f g` into `equalizerRGraph f g`. -/
@[expose, nolint defsWithUnderscore]
def equalizerLift {G H : RGraph.{u}} {f g : G ⟶ H} (s : Fork f g) :
    s.pt ⟶ equalizerRGraph f g where
  obj w := ⟨s.ι.obj w, ReflPrefunctor.congr_obj s.condition w⟩
  map {w₁ w₂} e :=
    ⟨s.ι.map e,
      (Quiver.homOfEq_eq_iff _ _
        (ReflPrefunctor.congr_obj s.condition w₁)
        (ReflPrefunctor.congr_obj s.condition w₂)).mp
        (ReflPrefunctor.congr_hom s.condition e)⟩
  map_id w := Subtype.ext (s.ι.map_id w)

/-- Limit witness confirming that `equalizerFork f g` is an equalizer cone in `RGraph.{u}`. -/
@[expose, nolint defsWithUnderscore]
def isLimitEqualizerFork {G H : RGraph.{u}} (f g : G ⟶ H) : IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk (equalizerFork f g) (fun s ↦ equalizerLift s) (fun _ ↦ rfl)
    (fun s m hm ↦ by
      have h_obj : ∀ w : s.pt, m.obj w = (equalizerLift s).obj w :=
        fun w ↦ Subtype.ext (ReflPrefunctor.congr_obj hm w)
      refine ReflPrefunctor.ext' h_obj (fun w₁ w₂ e ↦ Subtype.ext ?_)
      exact ((Quiver.homOfEq_eq_iff _ _ _ _).mp (ReflPrefunctor.congr_hom hm e)).trans
        (equalizerRGraph_homOfEq_val ((equalizerLift s).map e)
          (h_obj w₁).symm (h_obj w₂).symm).symm)

private theorem hasLimit_parallelPair_rgraph {G H : RGraph.{u}} (f g : G ⟶ H) :
    HasLimit (parallelPair f g) :=
  HasLimit.mk ⟨equalizerFork f g, isLimitEqualizerFork f g⟩

/-- The category `RGraph.{u}` has all equalizers. -/
scoped instance instHasEqualizersRGraph : CategoryTheory.Limits.HasEqualizers RGraph.{u} :=
  @hasEqualizers_of_hasLimit_parallelPair _ _ (fun {_ _ f g} ↦ hasLimit_parallelPair_rgraph f g)

/-- The category `RGraph.{u}` has all `u`-small limits. -/
scoped instance instHasLimitsRGraph : CategoryTheory.Limits.HasLimits RGraph.{u} :=
  has_limits_of_hasEqualizers_and_products

/-- The category `RGraph.{u}` has all finite limits. -/
scoped instance instHasFiniteLimitsRGraph : CategoryTheory.Limits.HasFiniteLimits RGraph.{u} :=
  hasFiniteLimits_of_hasLimits RGraph.{u}

/-- Explicit `CartesianMonoidalCategory` structure on `RGraph.{u}` whose monoidal unit is
definitionally `terminalRGraph.{u}` and whose tensor product `G ⊗ H` is definitionally
`prodRGraph G H`. -/
scoped instance instCartesianMonoidalCategoryRGraph :
    CategoryTheory.CartesianMonoidalCategory RGraph.{u} :=
  CategoryTheory.CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone terminalRGraph.{u}, isTerminalTerminalRGraph⟩
    (fun G H ↦ ⟨prodBinaryFan G H, isLimitProdBinaryFan G H⟩)

/-- The monoidal unit `𝟙_ RGraph.{u}` is definitionally `terminalRGraph.{u}`. -/
theorem rgraph_tensorUnit_def : (𝟙_ RGraph.{u}) = terminalRGraph.{u} := rfl

/-- The monoidal product `G ⊗ H` in `RGraph.{u}` is definitionally `prodRGraph G H`. -/
theorem rgraph_tensorObj_def (G H : RGraph.{u}) : (G ⊗ H) = prodRGraph G H := rfl

/-! ### 5. Exponential RGraphs and Cartesian Closedness -/

/-- Explicit exponential rgraph $B^A$ (`expRGraph A B`): vertices are rgraph morphisms `A ⟶ B`,
directed edges `f ⟶ g` are families `∀ ⦃x y : A⦄, (x ⟶ y) → (f.obj x ⟶ g.obj y)`, and the
distinguished loop at `f : A ⟶ B` is `fun _ _ e ↦ f.map e`. -/
@[expose, nolint defsWithUnderscore]
def expRGraph (A B : RGraph.{u}) : RGraph.{u} :=
  ⟨A ⟶ B, { Hom := fun f g ↦ ∀ ⦃x y : A⦄, (x ⟶ y) → (f.obj x ⟶ g.obj y),
            id := fun f _ _ e ↦ f.map e }⟩

private theorem expRGraph_homOfEq_apply {A B : RGraph.{u}}
    {f f' g g' : expRGraph A B} (η : f ⟶ g) (hf : f = f') (hg : g = g')
    {a₁ a₂ : A} (eA : a₁ ⟶ a₂) :
    (Quiver.homOfEq η hf hg) eA =
      Quiver.homOfEq (η eA) (ReflPrefunctor.congr_obj hf a₁)
        (ReflPrefunctor.congr_obj hg a₂) := by
  subst hf hg; rfl

/-- Evaluation morphism `prodRGraph A (expRGraph A B) ⟶ B` sending `(a, f)` to `f.obj a` and an
edge `(e_A, η)` to `η e_A`. -/
@[expose, nolint defsWithUnderscore]
def expEval (A B : RGraph.{u}) : prodRGraph A (expRGraph A B) ⟶ B where
  obj p := p.2.obj p.1
  map e := e.2 e.1
  map_id p := p.2.map_id p.1

/-- Forward currying map `(prodRGraph A X ⟶ B) → (X ⟶ expRGraph A B)`. -/
@[expose, nolint defsWithUnderscore]
def expCurry {A X B : RGraph.{u}} (Φ : prodRGraph A X ⟶ B) : X ⟶ expRGraph A B where
  obj x :=
    { obj := fun a ↦ Φ.obj (a, x)
      map := fun eA ↦ Φ.map (eA, 𝟙rq x)
      map_id := fun a ↦ Φ.map_id (a, x) }
  map eX _ _ eA := Φ.map (eA, eX)
  map_id _ := rfl

/-- Inverse uncurrying map `(X ⟶ expRGraph A B) → (prodRGraph A X ⟶ B)`. -/
@[expose, nolint defsWithUnderscore]
def expUncurry {A X B : RGraph.{u}} (Ψ : X ⟶ expRGraph A B) : prodRGraph A X ⟶ B where
  obj p := (Ψ.obj p.2).obj p.1
  map e := (Ψ.map e.2) e.1
  map_id p :=
    (congrFun (congrArg (fun η ↦ @η p.1 p.1) (Ψ.map_id p.2)) (𝟙rq p.1)).trans
      ((Ψ.obj p.2).map_id p.1)

/-- Currying equivalence `(prodRGraph A X ⟶ B) ≃ (X ⟶ expRGraph A B)` for exponential rgraphs. -/
@[expose, nolint defsWithUnderscore]
def expCurryEquiv {A X B : RGraph.{u}} : (prodRGraph A X ⟶ B) ≃ (X ⟶ expRGraph A B) where
  toFun := expCurry
  invFun := expUncurry
  left_inv Φ := ReflPrefunctor.ext' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  right_inv Ψ := by
    have h_obj : ∀ x : X, (expCurry (expUncurry Ψ)).obj x = Ψ.obj x := fun x ↦
      ReflPrefunctor.ext' (fun _ ↦ rfl) (fun a₁ a₂ eA ↦
        congrFun (congrArg (fun η ↦ @η a₁ a₂) (Ψ.map_id x)) eA)
    refine ReflPrefunctor.ext' h_obj (fun x₁ x₂ eX ↦ funext fun a₁ ↦ funext fun a₂ ↦ funext fun eA ↦
      (homOfEq_eq_self ((Ψ.map eX) eA)
        (ReflPrefunctor.congr_obj (h_obj x₁).symm a₁)
        (ReflPrefunctor.congr_obj (h_obj x₂).symm a₂)).symm.trans
        (expRGraph_homOfEq_apply (Ψ.map eX) (h_obj x₁).symm (h_obj x₂).symm eA).symm)

/-- Applying `expCurryEquiv` at vertex `x : X` and vertex `a : A` evaluates `Φ.obj (a, x)`. -/
@[simp, grind =]
theorem expCurryEquiv_apply_obj_obj {A X B : RGraph.{u}} (Φ : prodRGraph A X ⟶ B) (x : X) (a : A) :
    ((expCurryEquiv Φ).obj x).obj a = Φ.obj (a, x) := rfl

/-- Applying `expCurryEquiv.symm` coincides with whiskering by `A` followed by `expEval A B`. -/
theorem expCurryEquiv_symm_eq_comp_expEval {A X B : RGraph.{u}} (Ψ : X ⟶ expRGraph A B) :
    expCurryEquiv.symm Ψ = (A ◁ Ψ) ≫ expEval A B :=
  ReflPrefunctor.ext' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Covariant exponential endofunctor `(-)^A : RGraph.{u} ⥤ RGraph.{u}` postcomposing with morphisms
in the target variable. -/
@[expose, nolint defsWithUnderscore]
def expFunctor (A : RGraph.{u}) : RGraph.{u} ⥤ RGraph.{u} where
  obj B := expRGraph A B
  map k := { obj := fun f ↦ f ≫ k, map := fun η _ _ e ↦ k.map (η e), map_id := fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Adjunction `tensorLeft A ⊣ expFunctor A` witnessing exponential transpose in `RGraph.{u}`. -/
@[expose, nolint defsWithUnderscore]
def expAdjunction (A : RGraph.{u}) : MonoidalCategory.tensorLeft A ⊣ expFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ expCurryEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦
        ReflPrefunctor.ext' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      homEquiv_naturality_right := fun Φ k ↦ by
        have h_obj : ∀ x, (expCurry (Φ ≫ k)).obj x =
            (expCurry Φ ≫ (expFunctor A).map k).obj x :=
          fun _ ↦ ReflPrefunctor.ext' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        refine ReflPrefunctor.ext' h_obj (fun x₁ x₂ eX ↦ ?_)
        funext a₁ a₂ eA
        exact (homOfEq_eq_self (((expCurry Φ ≫ (expFunctor A).map k).map eX) eA)
          (ReflPrefunctor.congr_obj (h_obj x₁).symm a₁)
          (ReflPrefunctor.congr_obj (h_obj x₂).symm a₂)).symm.trans
          (expRGraph_homOfEq_apply ((expCurry Φ ≫ (expFunctor A).map k).map eX)
            (h_obj x₁).symm (h_obj x₂).symm eA).symm }

/-- Cartesian closed (`MonoidalClosed`) structure on `RGraph.{u}` with `(ihom A).obj B =
expRGraph A B` definitionally. -/
scoped instance instMonoidalClosedRGraph : CategoryTheory.MonoidalClosed RGraph.{u} where
  closed A := { rightAdj := expFunctor A, adj := expAdjunction A }

/-- The internal hom `(ihom A).obj B` in `RGraph.{u}` is definitionally `expRGraph A B`. -/
theorem rgraph_ihom_obj_def (A B : RGraph.{u}) :
    (CategoryTheory.ihom A).obj B = expRGraph A B := rfl

/-- Every Cartesian product functor `Limits.prod.functor.obj A` on `RGraph.{u}` is a left adjoint,
confirming that `RGraph.{u}` has exponentials. -/
theorem rgraph_hasExponentials (A : RGraph.{u}) :
    (CategoryTheory.Limits.prod.functor.obj A).IsLeftAdjoint :=
  CategoryTheory.CartesianMonoidalCategory.isLeftAdjoint_prod_functor A

/-! ### 6. Monomorphisms, the 5-Edge Truth-Value RGraph, Classifier, and Elementary Topos -/

/-- An rgraph morphism `m : U ⟶ X` is a categorical monomorphism in `RGraph.{u}` if and only if it
is injective on vertices and injective on every hom-type `a ⟶ b`. -/
theorem mono_iff_injective {U X : RGraph.{u}} (m : U ⟶ X) :
    CategoryTheory.Mono m ↔
      Function.Injective m.obj ∧ ∀ ⦃a b : U⦄, Function.Injective (@m.map a b) := by
  constructor
  · intro hm
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun a b e₁ e₂ he ↦ ?_⟩
    · have hcomp : globalElementOfVertex a₁ ≫ m = globalElementOfVertex a₂ ≫ m := by
        rw [globalElementOfVertex_comp, globalElementOfVertex_comp, ha]
      exact ReflPrefunctor.congr_obj ((cancel_mono m).mp hcomp) bangOne
    · let φ₁ : walkingEdgeRGraph.{u} ⟶ U := (walkingEdgeHomEquiv U).symm ⟨a, b, e₁⟩
      let φ₂ : walkingEdgeRGraph.{u} ⟶ U := (walkingEdgeHomEquiv U).symm ⟨a, b, e₂⟩
      have hcomp : φ₁ ≫ m = φ₂ ≫ m := by
        apply (walkingEdgeHomEquiv X).injective
        have h₁ : walkingEdgeHomEquiv X (φ₁ ≫ m) = ⟨m.obj a, m.obj b, m.map e₁⟩ :=
          (walkingEdgeHomEquiv_comp φ₁ m).trans
            (congrArg (mapRGraphEdge m) (Equiv.apply_symm_apply (walkingEdgeHomEquiv U) _))
        have h₂ : walkingEdgeHomEquiv X (φ₂ ≫ m) = ⟨m.obj a, m.obj b, m.map e₂⟩ :=
          (walkingEdgeHomEquiv_comp φ₂ m).trans
            (congrArg (mapRGraphEdge m) (Equiv.apply_symm_apply (walkingEdgeHomEquiv U) _))
        exact h₁.trans
          ((congrArg (fun ψ ↦ (⟨m.obj a, m.obj b, ψ⟩ : RGraphEdge X)) he).trans h₂.symm)
      have hφ : φ₁ = φ₂ := (cancel_mono m).mp hcomp
      exact sigma_homOfEq_eq e₁ e₂ rfl rfl
        ((Equiv.apply_symm_apply (walkingEdgeHomEquiv U) _).symm.trans
          ((congrArg (walkingEdgeHomEquiv U) hφ).trans
            (Equiv.apply_symm_apply (walkingEdgeHomEquiv U) _)))
  · rintro ⟨hobj, hmap⟩
    refine ⟨fun {W} g₁ g₂ hg ↦ ?_⟩
    have h_obj : ∀ w : W, g₁.obj w = g₂.obj w :=
      fun w ↦ hobj (ReflPrefunctor.congr_obj hg w)
    refine ReflPrefunctor.ext' h_obj (fun w₁ w₂ e ↦ hmap ?_)
    exact ((Quiver.homOfEq_eq_iff _ _ _ _).mp (ReflPrefunctor.congr_hom hg e)).trans
      (map_homOfEq m (g₂.map e) (h_obj w₁).symm (h_obj w₂).symm).symm

/-- Hom-type family for the 2-vertex, 5-edge truth-value rgraph $\Omega$: two edges `true ⟶ true`
and one edge in each of the remaining three endpoint pairs. -/
@[expose, nolint defsWithUnderscore]
def truthValueHom : ULift.{u} Bool → ULift.{u} Bool → Type u
  | ⟨true⟩, ⟨true⟩ => ULift.{u} Bool
  | ⟨true⟩, ⟨false⟩ | ⟨false⟩, ⟨true⟩ | ⟨false⟩, ⟨false⟩ => PUnit.{u + 1}

/-- The 2-vertex, 5-edge truth-value rgraph $\Omega$ for `RGraph.{u}`, having vertices `trueVert`
and `falseVert`, two loops `loopTrue` (distinguished) and `otherTrue` at `trueVert`, a single
distinguished loop `loopFalse` at `falseVert`, and single cross-edges `trueToFalse` and
`falseToTrue`. -/
@[expose, nolint defsWithUnderscore]
def truthValueRGraph : RGraph.{u} :=
  ⟨ULift.{u} Bool,
    { Hom := truthValueHom
      id := fun | ⟨true⟩ => ULift.up true | ⟨false⟩ => PUnit.unit }⟩

/-- The vertex $\mathit{true}$ of `truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
def trueVert : truthValueRGraph.{u} := ULift.up true

/-- The vertex $\mathit{false}$ of `truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
def falseVert : truthValueRGraph.{u} := ULift.up false

/-- The vertices `trueVert` and `falseVert` of `truthValueRGraph` are distinct. -/
theorem trueVert_ne_falseVert : (trueVert.{u} : truthValueRGraph.{u}) ≠ falseVert.{u} :=
  fun h ↦ Bool.noConfusion (ULift.up.inj h)

/-- The distinguished loop edge $l_{\mathit{true}} : \mathit{true} \to \mathit{true}$ of
`truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
def loopTrue : (trueVert.{u} ⟶ trueVert.{u}) := ULift.up true

/-- The non-distinguished loop edge $\mathit{true} \to \mathit{true}$ of `truthValueRGraph`,
classifying ambient edges outside a subobject whose endpoints both belong to the subobject. -/
@[expose, nolint defsWithUnderscore]
def otherTrue : (trueVert.{u} ⟶ trueVert.{u}) := ULift.up false

/-- The two loops `loopTrue` and `otherTrue` at `trueVert` are distinct. -/
theorem loopTrue_ne_otherTrue : (loopTrue.{u} : trueVert.{u} ⟶ trueVert.{u}) ≠ otherTrue.{u} :=
  fun h ↦ Bool.noConfusion (ULift.up.inj h)

/-- The distinguished loop edge $l_{\mathit{false}} : \mathit{false} \to \mathit{false}$ of
`truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
def loopFalse : (falseVert.{u} ⟶ falseVert.{u}) := PUnit.unit

/-- The unique directed edge $\mathit{true} \to \mathit{false}$ of `truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
def trueToFalse : (trueVert.{u} ⟶ falseVert.{u}) := PUnit.unit

/-- The unique directed edge $\mathit{false} \to \mathit{true}$ of `truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
def falseToTrue : (falseVert.{u} ⟶ trueVert.{u}) := PUnit.unit

/-- `falseVert ⟶ falseVert` in `truthValueRGraph` has `loopFalse` as its unique element. -/
scoped instance instUniqueTruthFF : Unique (falseVert.{u} ⟶ falseVert.{u}) where
  default := loopFalse
  uniq e := by rcases e with ⟨⟩; rfl

/-- `trueVert ⟶ falseVert` in `truthValueRGraph` has `trueToFalse` as its unique element. -/
scoped instance instUniqueTruthTF : Unique (trueVert.{u} ⟶ falseVert.{u}) where
  default := trueToFalse
  uniq e := by rcases e with ⟨⟩; rfl

/-- `falseVert ⟶ trueVert` in `truthValueRGraph` has `falseToTrue` as its unique element. -/
scoped instance instUniqueTruthFT : Unique (falseVert.{u} ⟶ trueVert.{u}) where
  default := falseToTrue
  uniq e := by rcases e with ⟨⟩; rfl

/-- Explicit bijection `RGraphEdge truthValueRGraph ≃ ULift.{u} (Fin 5)` confirming that
`truthValueRGraph` has exactly five directed edges. -/
@[expose, nolint defsWithUnderscore]
def truthValueRGraphEdgeEquivFin5 : RGraphEdge truthValueRGraph.{u} ≃ ULift.{u} (Fin 5) where
  toFun
    | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ULift.up 0
    | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ULift.up 1
    | ⟨⟨false⟩, ⟨false⟩, ⟨⟩⟩ => ULift.up 2
    | ⟨⟨true⟩, ⟨false⟩, ⟨⟩⟩ => ULift.up 3
    | ⟨⟨false⟩, ⟨true⟩, ⟨⟩⟩ => ULift.up 4
  invFun
    | ⟨⟨0, _⟩⟩ => ⟨trueVert, trueVert, loopTrue⟩
    | ⟨⟨1, _⟩⟩ => ⟨trueVert, trueVert, otherTrue⟩
    | ⟨⟨2, _⟩⟩ => ⟨falseVert, falseVert, loopFalse⟩
    | ⟨⟨3, _⟩⟩ => ⟨trueVert, falseVert, trueToFalse⟩
    | ⟨⟨4, _⟩⟩ => ⟨falseVert, trueVert, falseToTrue⟩
  left_inv := by
    rintro ⟨⟨false | true⟩, ⟨false | true⟩, e⟩
    · rcases e with ⟨⟩; rfl
    · rcases e with ⟨⟩; rfl
    · rcases e with ⟨⟩; rfl
    · rcases e with ⟨false | true⟩ <;> rfl
  right_inv := by
    intro ⟨⟨i, hi⟩⟩
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

/-- The truth morphism $\mathrm{true} : 1 \to \Omega$ sending `bangOne` to `trueVert` and the unique
loop of $1$ to `loopTrue`. -/
@[expose, nolint defsWithUnderscore]
def truthMorphism : terminalRGraph.{u} ⟶ truthValueRGraph.{u} :=
  globalElementOfVertex trueVert

/-- `truthMorphism` maps `bangOne` to `trueVert`. -/
@[simp, grind =]
theorem truthMorphism_obj (x : terminalRGraph.{u}) :
    truthMorphism.obj x = trueVert := rfl

/-- `truthMorphism` maps every edge of `terminalRGraph` to `loopTrue`. -/
@[simp, grind =]
theorem truthMorphism_map {x y : terminalRGraph.{u}} (e : x ⟶ y) :
    truthMorphism.map e = loopTrue := rfl

/-- Construct an edge `b₁ ⟶ b₂` in `truthValueRGraph` from a Boolean membership flag (selecting
`loopTrue` vs `otherTrue` when both endpoints equal `trueVert`). -/
@[expose, nolint defsWithUnderscore]
def mkTruthEdge : (b₁ b₂ : truthValueRGraph.{u}) → Bool → (b₁ ⟶ b₂)
  | ⟨true⟩, ⟨true⟩, flag => ULift.up flag
  | ⟨true⟩, ⟨false⟩, _ | ⟨false⟩, ⟨true⟩, _ | ⟨false⟩, ⟨false⟩, _ => PUnit.unit

private theorem mkTruthEdge_self_true (b : truthValueRGraph.{u}) :
    mkTruthEdge b b true = 𝟙rq b := by rcases b with ⟨false | true⟩ <;> rfl

private theorem homOfEq_mkTruthEdge {b₁ b₂ b₁' b₂' : truthValueRGraph.{u}}
    (h₁ : b₁ = b₁') (h₂ : b₂ = b₂') (flag : Bool) :
    Quiver.homOfEq (mkTruthEdge b₁ b₂ flag) h₁ h₂ = mkTruthEdge b₁' b₂' flag := by
  subst h₁ h₂; rfl

/-- Classical Boolean indicator for membership of `y : β` in `Set.range f`. -/
noncomputable def memRangeBool {α β : Type u} (f : α → β) (y : β) : Bool := by
  classical exact decide (y ∈ Set.range f)

private theorem memRangeBool_eq_true_iff {α β : Type u} (f : α → β) (y : β) :
    memRangeBool f y = true ↔ y ∈ Set.range f := by
  unfold memRangeBool; classical exact decide_eq_true_iff

private theorem bool_eq_false_or_eq_true (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem truthValueVert_eq_of_iff (z : truthValueRGraph.{u}) (b : Bool)
    (h : z = trueVert ↔ b = true) : z = ULift.up b := by
  rcases z with ⟨false | true⟩ <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) trueVert_ne_falseVert.symm
  · exact absurd (h.mp rfl) Bool.noConfusion
  · rfl

private theorem truthValueTT_eq_of_iff (z : trueVert.{u} ⟶ trueVert.{u}) (b : Bool)
    (h : z = loopTrue ↔ b = true) : z = ULift.up b := by
  rcases z with ⟨false | true⟩ <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) loopTrue_ne_otherTrue.symm
  · exact absurd (h.mp rfl) Bool.noConfusion
  · rfl

/-- Characteristic rgraph morphism $\chi_m : X \to \Omega$ classifying a monomorphism `m : U ⟶ X`
by vertex-range and edge-range membership. -/
noncomputable def truthChar {U X : RGraph.{u}} (m : U ⟶ X) :
    X ⟶ truthValueRGraph.{u} where
  obj x := ULift.up (memRangeBool m.obj x)
  map {x y} e :=
    mkTruthEdge (ULift.up (memRangeBool m.obj x)) (ULift.up (memRangeBool m.obj y))
      (memRangeBool (mapRGraphEdge m) ⟨x, y, e⟩)
  map_id x := by
    rcases bool_eq_false_or_eq_true (memRangeBool m.obj x) with hx | hx
    · have hxf : (ULift.up (memRangeBool m.obj x) : truthValueRGraph.{u}) = falseVert :=
        congrArg ULift.up hx
      exact @eq_of_homOfEq_subsingleton _ _ _ _ falseVert.{u} falseVert.{u} inferInstance
        hxf hxf _ _
    · obtain ⟨a, ha⟩ := (memRangeBool_eq_true_iff m.obj x).mp hx
      subst ha
      have he : memRangeBool (mapRGraphEdge m) ⟨m.obj a, m.obj a, 𝟙rq (m.obj a)⟩ = true :=
        (memRangeBool_eq_true_iff _ _).mpr ⟨distinguishedEdge U a, by
          simp [mapRGraphEdge, distinguishedEdge]⟩
      exact (congrArg (mkTruthEdge _ _) he).trans (mkTruthEdge_self_true _)

private theorem truthChar_obj_eq_trueVert_iff {U X : RGraph.{u}} (m : U ⟶ X) (x : X) :
    (truthChar m).obj x = trueVert ↔ x ∈ Set.range m.obj := by
  change (ULift.up (memRangeBool m.obj x) : truthValueRGraph.{u}) = ULift.up true ↔ _
  rw [ULift.up.injEq, memRangeBool_eq_true_iff]

private theorem isPullback_truthChar {U X : RGraph.{u}} (m : U ⟶ X) [Mono m] :
    IsPullback m (isTerminalTerminalRGraph.from U) (truthChar m) truthMorphism := by
  classical
  obtain ⟨hobj, hmap⟩ := (mono_iff_injective m).mp inferInstance
  have hw : CommSq m (isTerminalTerminalRGraph.from U) (truthChar m) truthMorphism := by
    refine ⟨ReflPrefunctor.ext' (fun a ↦ (truthChar_obj_eq_trueVert_iff m (m.obj a)).mpr ⟨a, rfl⟩)
      (fun a b φ ↦ ?_)⟩
    have ha := (truthChar_obj_eq_trueVert_iff m (m.obj a)).mpr ⟨a, rfl⟩
    have hb := (truthChar_obj_eq_trueVert_iff m (m.obj b)).mpr ⟨b, rfl⟩
    have he := (memRangeBool_eq_true_iff (mapRGraphEdge m) ⟨m.obj a, m.obj b, m.map φ⟩).mpr
      ⟨⟨a, b, φ⟩, rfl⟩
    exact (Quiver.eq_homOfEq_iff _ _ ha.symm hb.symm).mpr
      ((homOfEq_mkTruthEdge ha hb _).trans (congrArg ULift.up he))
  have hcone : ∀ c : PullbackCone (truthChar m) truthMorphism,
      ∃ l : c.pt ⟶ U, l ≫ m = c.fst := fun c ↦ by
    have hc_vert : ∀ w : c.pt, c.fst.obj w ∈ Set.range m.obj := fun w ↦
      (truthChar_obj_eq_trueVert_iff m (c.fst.obj w)).mp (ReflPrefunctor.congr_obj c.condition w)
    let liftObj : c.pt → U := fun w ↦ (hc_vert w).choose
    have hliftObj : ∀ w : c.pt, m.obj (liftObj w) = c.fst.obj w := fun w ↦ (hc_vert w).choose_spec
    have hc_edge : ∀ {w₁ w₂ : c.pt} (e : w₁ ⟶ w₂),
        ∃ φ : liftObj w₁ ⟶ liftObj w₂,
          m.map φ = Quiver.homOfEq (c.fst.map e) (hliftObj w₁).symm (hliftObj w₂).symm := by
      intro w₁ w₂ e
      have hce := ReflPrefunctor.congr_hom c.condition e
      have hrng : ⟨c.fst.obj w₁, c.fst.obj w₂, c.fst.map e⟩ ∈ Set.range (mapRGraphEdge m) := by
        apply (memRangeBool_eq_true_iff _ _).mp
        exact ULift.up.inj ((homOfEq_mkTruthEdge
          (ReflPrefunctor.congr_obj c.condition w₁) (ReflPrefunctor.congr_obj c.condition w₂)
          (memRangeBool (mapRGraphEdge m) ⟨c.fst.obj w₁, c.fst.obj w₂, c.fst.map e⟩)).symm.trans
          hce)
      obtain ⟨⟨a, b, φ₀⟩, hφ₀⟩ := hrng
      obtain rfl : a = liftObj w₁ := hobj ((congrArg RGraphEdge.src hφ₀).trans (hliftObj w₁).symm)
      obtain rfl : b = liftObj w₂ := hobj ((congrArg RGraphEdge.tgt hφ₀).trans (hliftObj w₂).symm)
      exact ⟨φ₀, sigma_homOfEq_eq (m.map φ₀) (c.fst.map e) (hliftObj w₁).symm (hliftObj w₂).symm
        hφ₀⟩
    refine ⟨{ obj := liftObj, map := fun e ↦ (hc_edge e).choose, map_id := fun w ↦ hmap <|
      (hc_edge (𝟙rq w)).choose_spec.trans <|
        (congrArg (fun ψ ↦ Quiver.homOfEq ψ (hliftObj w).symm (hliftObj w).symm)
          (c.fst.map_id w)).trans <|
          (ReflQuiver.homOfEq_id (hliftObj w).symm).trans (m.map_id (liftObj w)).symm },
      ReflPrefunctor.ext' hliftObj (fun _ _ e ↦ (hc_edge e).choose_spec)⟩
  exact IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk hw.w
    (fun c ↦ (hcone c).choose) (fun c ↦ (hcone c).choose_spec)
    (fun _ ↦ Subsingleton.elim _ _)
    (fun c _ hk _ ↦ (cancel_mono m).mp (hk.trans (hcone c).choose_spec.symm)))

private theorem uniq_truthChar {U X : RGraph.{u}} (m : U ⟶ X)
    (χ' : X ⟶ truthValueRGraph.{u})
    (hpb : IsPullback m (isTerminalTerminalRGraph.from U) χ' truthMorphism) :
    χ' = truthChar m := by
  have h_obj : ∀ x : X, χ'.obj x = (truthChar m).obj x := fun x ↦ by
    refine truthValueVert_eq_of_iff (χ'.obj x) (memRangeBool m.obj x)
      (Iff.trans ?_ (memRangeBool_eq_true_iff m.obj x).symm)
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ ReflPrefunctor.congr_obj hpb.w a⟩
    have hcomm : globalElementOfVertex x ≫ χ' = 𝟙 terminalRGraph.{u} ≫ truthMorphism := by
      rw [globalElementOfVertex_comp, Category.id_comp, hx]; rfl
    obtain ⟨l, hl, _⟩ := hpb.exists_lift (globalElementOfVertex x) (𝟙 terminalRGraph.{u}) hcomm
    exact ⟨l.obj bangOne, ReflPrefunctor.congr_obj hl bangOne⟩
  refine ReflPrefunctor.ext' h_obj (fun x y e ↦ ?_)
  rcases bool_eq_false_or_eq_true (memRangeBool m.obj x) with hbx | hbx <;>
    rcases bool_eq_false_or_eq_true (memRangeBool m.obj y) with hby | hby
  · exact @eq_of_homOfEq_subsingleton _ _ _ _ falseVert.{u} falseVert.{u} inferInstance
      ((h_obj x).trans (congrArg ULift.up hbx)) ((h_obj y).trans (congrArg ULift.up hby)) _ _
  · exact @eq_of_homOfEq_subsingleton _ _ _ _ falseVert.{u} trueVert.{u} inferInstance
      ((h_obj x).trans (congrArg ULift.up hbx)) ((h_obj y).trans (congrArg ULift.up hby)) _ _
  · exact @eq_of_homOfEq_subsingleton _ _ _ _ trueVert.{u} falseVert.{u} inferInstance
      ((h_obj x).trans (congrArg ULift.up hbx)) ((h_obj y).trans (congrArg ULift.up hby)) _ _
  · have hb₁ : (truthChar m).obj x = trueVert := congrArg ULift.up hbx
    have hb₂ : (truthChar m).obj y = trueVert := congrArg ULift.up hby
    have hx_true : χ'.obj x = trueVert := (h_obj x).trans hb₁
    have hy_true : χ'.obj y = trueVert := (h_obj y).trans hb₂
    have hrhs : Quiver.homOfEq
        (Quiver.homOfEq ((truthChar m).map e) (h_obj x).symm (h_obj y).symm) hx_true hy_true =
        ULift.up (memRangeBool (mapRGraphEdge m) ⟨x, y, e⟩) :=
      (Quiver.homOfEq_trans ((truthChar m).map e) (h_obj x).symm (h_obj y).symm
        hx_true hy_true).trans
        (homOfEq_mkTruthEdge hb₁ hb₂ (memRangeBool (mapRGraphEdge m) ⟨x, y, e⟩))
    have hlhs_iff : Quiver.homOfEq (χ'.map e) hx_true hy_true = loopTrue ↔
        ⟨x, y, e⟩ ∈ Set.range (mapRGraphEdge m) := by
      constructor
      · intro hlhs
        let f_e : walkingEdgeRGraph.{u} ⟶ X := (walkingEdgeHomEquiv X).symm ⟨x, y, e⟩
        have hcomm : f_e ≫ χ' =
            isTerminalTerminalRGraph.from walkingEdgeRGraph.{u} ≫ truthMorphism :=
          ReflPrefunctor.ext'
            (fun v ↦ by rcases walkingEdgeRGraph_vert_cases v with rfl | rfl <;> assumption)
            (fun v₁ v₂ φ ↦ by
              rcases walkingEdgeRGraph_vert_cases v₁ with rfl | rfl <;>
                rcases walkingEdgeRGraph_vert_cases v₂ with rfl | rfl
              · obtain rfl : φ = 𝟙rq sVert := Subsingleton.elim _ _
                exact ((f_e ≫ χ').map_id sVert).trans (ReflQuiver.homOfEq_id hx_true.symm).symm
              · obtain rfl : φ = edgeOneE := Subsingleton.elim _ _
                exact (Quiver.eq_homOfEq_iff _ _ hx_true.symm hy_true.symm).mpr hlhs
              · exact PEmpty.elim φ
              · obtain rfl : φ = 𝟙rq tVert := Subsingleton.elim _ _
                exact ((f_e ≫ χ').map_id tVert).trans (ReflQuiver.homOfEq_id hy_true.symm).symm)
        obtain ⟨l, hl, _⟩ := hpb.exists_lift f_e
          (isTerminalTerminalRGraph.from walkingEdgeRGraph.{u}) hcomm
        exact ⟨walkingEdgeHomEquiv U l, (walkingEdgeHomEquiv_comp l m).symm.trans
          ((congrArg (walkingEdgeHomEquiv X) hl).trans
            (Equiv.apply_symm_apply (walkingEdgeHomEquiv X) ⟨x, y, e⟩))⟩
      · rintro ⟨⟨a, b, φ⟩, hφ⟩
        obtain rfl : m.obj a = x := congrArg RGraphEdge.src hφ
        obtain rfl : m.obj b = y := congrArg RGraphEdge.tgt hφ
        obtain rfl : m.map φ = e := sigma_homOfEq_eq (m.map φ) e rfl rfl hφ
        exact ReflPrefunctor.congr_hom hpb.w φ
    have hgoal : Quiver.homOfEq (χ'.map e) hx_true hy_true =
        ULift.up (memRangeBool (mapRGraphEdge m) ⟨x, y, e⟩) :=
      truthValueTT_eq_of_iff _ _ (hlhs_iff.trans (memRangeBool_eq_true_iff _ _).symm)
    exact Quiver.homOfEq_injective hx_true hy_true (hgoal.trans hrhs.symm)

/-- Explicit subobject classifier `CategoryTheory.Subobject.Classifier RGraph.{u}` with truth-value
object `truthValueRGraph` and truth arrow `truthMorphism : terminalRGraph ⟶ truthValueRGraph`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def truthValueClassifier : CategoryTheory.Subobject.Classifier RGraph.{u} :=
  CategoryTheory.Subobject.Classifier.mkOfTerminalΩ₀
    terminalRGraph.{u} isTerminalTerminalRGraph truthValueRGraph.{u} truthMorphism
    (fun m _ ↦ truthChar m) (fun m _ ↦ by exact isPullback_truthChar m)
    (fun m _ χ' hpb ↦ by exact uniq_truthChar m χ' hpb)

/-- The truth-value object of `truthValueClassifier` is `truthValueRGraph`. -/
@[simp, grind =]
theorem truthValueClassifier_Ω : truthValueClassifier.{u}.Ω = truthValueRGraph.{u} := rfl

/-- The truth domain of `truthValueClassifier` is `terminalRGraph`. -/
@[simp, grind =]
theorem truthValueClassifier_Ω₀ : truthValueClassifier.{u}.Ω₀ = terminalRGraph.{u} := rfl

/-- The truth morphism of `truthValueClassifier` is `truthMorphism`. -/
@[simp, grind =]
theorem truthValueClassifier_truth : truthValueClassifier.{u}.truth = truthMorphism.{u} := rfl

/-- Scoped `HasSubobjectClassifier` instance on `RGraph.{u}` backed by `truthValueClassifier`. -/
scoped instance instHasSubobjectClassifierRGraph :
    CategoryTheory.HasSubobjectClassifier RGraph.{u} :=
  ⟨⟨truthValueClassifier⟩⟩

/-- The category `RGraph.{u}` admits a subobject classifier, namely `truthValueRGraph`. -/
theorem rgraph_hasSubobjectClassifier : CategoryTheory.HasSubobjectClassifier RGraph.{u} :=
  inferInstance

/-- Scoped `IsElementaryTopos` instance confirming that `RGraph.{u}` is an elementary topos. -/
scoped instance instIsElementaryToposRGraph :
    CategoryTheory.IsElementaryTopos RGraph.{u} :=
  CategoryTheory.IsElementaryTopos.ofCartesianClosed

/-- The category `RGraph.{u}` of reflexive, directed graphs is a Lawvere–Tierney elementary
topos. -/
theorem rgraph_isElementaryTopos : CategoryTheory.IsElementaryTopos RGraph.{u} :=
  inferInstance

attribute [nolint defsWithUnderscore] IsComplete IsDiscrete IsTournament RGraph RGraphEdge
attribute [nolint defsWithUnderscore] discreteTwoRGraph instCartesianMonoidalCategoryRGraph
attribute [nolint defsWithUnderscore] instMonoidalClosedRGraph instUniqueFromEmptyRGraph
attribute [nolint defsWithUnderscore] instUniqueTerminalRGraphHom instUniqueTerminalRGraphVert
attribute [nolint defsWithUnderscore] instUniqueToTerminalRGraph instUniqueTruthFF instUniqueTruthFT
attribute [nolint defsWithUnderscore] instUniqueTruthTF instUniqueWalkingEdgeSS
attribute [nolint defsWithUnderscore] instUniqueWalkingEdgeST instUniqueWalkingEdgeTT memRangeBool
attribute [nolint defsWithUnderscore] rgraphEdgeFiberEquiv truthChar

end Papers.arxiv_2301_10952
