module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.TotalListWeighting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Small-Automorphism List Colourings (`arXiv:2306.12178v1`)

Core definitions, `@[simp]` / `_def` / `_iff` APIs, and canonical `PaperLib` bridges for
Jakub Kwaśny and Marcin Stawiski, *Breaking small automorphisms by list colourings*
(`arXiv:2306.12178v1`).

## Main declarations

- **Small automorphisms and rooted automorphisms** (`Papers.arxiv_2306_12178`):
  `IsSmallAut`, `FixesRoot`, `IsK2Graph`, `HasNoK2Component`.
- **Symmetry breaking for edge colourings** (`Papers.arxiv_2306_12178`):
  `EdgePreserves` (defined via `SimpleGraph.EdgeLabeling.PreservedBy`), `EdgeBreaks`,
  `BreaksSmallAuts`, `BreaksRootedSmallAuts`, `EdgeFromLists`.
- **Small distinguishing index and small list distinguishing index** (`Papers.arxiv_2306_12178`):
  `AdmitsSmallDistinguishingEdgeLabeling`, `smallDistinguishingIndex`,
  `AdmitsSmallListDistinguishingEdgeLabeling`, `smallListDistinguishingIndex`.
- **List total colourings and symmetry breaking** (`Papers.arxiv_2306_12178`):
  `TotalLabeling`, `TotalLabeling.equivTotalWeighting`, `TotalLabeling.Preserves`,
  `TotalLabeling.Breaks`, `TotalLabeling.BreaksSmallAuts`, `TotalLabeling.FromLists`,
  `AdmitsSmallDistinguishingTotalLabeling`, `smallDistinguishingTotalIndex`,
  `AdmitsSmallListDistinguishingTotalLabeling`, `smallListDistinguishingTotalIndex`.
- **Subgraph local finiteness** (`Papers.arxiv_2306_12178`):
  `locallyFiniteInduce`, `locallyFiniteConnectedComponent`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Section 1 (`main.tex:50–62`): small automorphisms, $K_2$-component exclusion, small
    distinguishing index $D'_s(G)$, and small list distinguishing index $D'_{l,s}(G)$.
  - Section 2 (`main.tex:69`): rooted graphs $(G, r)$ and rooted automorphisms $\mathrm{Aut}(G, r)$.
  - Section 3 (`main.tex:125–128`): total colourings from lists $\{L_x\}_{x \in V \cup E}$.

## Formalization notes

See `Papers/arxiv_2306_12178/README.md` (`## Formalization Notes`) regarding the sharpness
remark on $C_4$ at `main.tex:62`.
-/

@[expose] public section

namespace SimpleGraph
export PaperLib.SimpleGraph (HasIsolatedEdge distinguishingIndex)
namespace EdgeLabeling
export PaperLib.SimpleGraph.EdgeLabeling (PreservedBy IsDistinguishing)
end EdgeLabeling
end SimpleGraph

namespace Papers.arxiv_2306_12178

open SimpleGraph

/-! ### 1. Small Automorphisms, Rooted Automorphisms, and $K_2$-Component Exclusion -/

section BasicPredicates

variable {V : Type*}

/-- An automorphism `φ : G ≃g G` is **small** if it maps at least one vertex `v` to a neighbour
`φ v` of `v` in `G`. -/
def IsSmallAut (G : SimpleGraph V) (φ : G ≃g G) : Prop :=
  ∃ v : V, G.Adj v (φ v)

lemma isSmallAut_def (G : SimpleGraph V) (φ : G ≃g G) :
    IsSmallAut G φ = ∃ v : V, G.Adj v (φ v) := rfl

@[simp, grind =]
lemma isSmallAut_iff {G : SimpleGraph V} {φ : G ≃g G} :
    IsSmallAut G φ ↔ ∃ v : V, G.Adj v (φ v) := Iff.rfl

/-- An automorphism `φ : G ≃g G` **fixes the root** `r : V` (`φ ∈ Aut(G, r)`). -/
def FixesRoot (G : SimpleGraph V) (φ : G ≃g G) (r : V) : Prop :=
  φ r = r

lemma fixesRoot_def (G : SimpleGraph V) (φ : G ≃g G) (r : V) :
    FixesRoot G φ r = (φ r = r) := rfl

@[simp, grind =]
lemma fixesRoot_iff {G : SimpleGraph V} {φ : G ≃g G} {r : V} :
    FixesRoot G φ r ↔ φ r = r := Iff.rfl

/-- A simple graph `G` is isomorphic to $K_2$ if it is isomorphic to `(⊤ : SimpleGraph (Fin 2))`. -/
def IsK2Graph (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))

lemma isK2Graph_def (G : SimpleGraph V) :
    IsK2Graph G = Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := rfl

@[simp, grind =]
lemma isK2Graph_iff {G : SimpleGraph V} :
    IsK2Graph G ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := Iff.rfl

/-- A simple graph `G` has **no $K_2$ component** if none of its connected components induces a
graph isomorphic to $K_2$. -/
def HasNoK2Component (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ¬ IsK2Graph C.toSimpleGraph

lemma hasNoK2Component_def (G : SimpleGraph V) :
    HasNoK2Component G = ∀ C : G.ConnectedComponent, ¬ IsK2Graph C.toSimpleGraph := rfl

@[simp, grind =]
lemma hasNoK2Component_iff {G : SimpleGraph V} :
    HasNoK2Component G ↔ ∀ C : G.ConnectedComponent, ¬ IsK2Graph C.toSimpleGraph := Iff.rfl

end BasicPredicates

/-! ### 2. Symmetry Breaking for Edge Colourings and List Edge Colourings -/

section EdgeSymmetryBreaking

variable {V K : Type*} {G : SimpleGraph V}

/-- An edge colouring `c : G.EdgeLabeling K` **preserves** an automorphism `φ : G ≃g G` if every
edge has the same colour as its image under `φ` (reusing
`SimpleGraph.EdgeLabeling.PreservedBy`). -/
def EdgePreserves (c : G.EdgeLabeling K) (φ : G ≃g G) : Prop :=
  c.PreservedBy φ

lemma edgePreserves_def (c : G.EdgeLabeling K) (φ : G ≃g G) :
    EdgePreserves c φ = c.PreservedBy φ := rfl

/-- Equivalence between `EdgePreserves` and `SimpleGraph.EdgeLabeling.PreservedBy`. -/
theorem edgePreserves_iff_preservedBy {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgePreserves c φ ↔ c.PreservedBy φ := Iff.rfl

@[simp, grind =]
lemma edgePreserves_iff {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgePreserves c φ ↔ ∀ e : G.edgeSet, c (φ.mapEdgeSet e) = c e := Iff.rfl

/-- An edge colouring `c` **breaks** an automorphism `φ : G ≃g G` if `φ` is not preserved by `c`,
i.e. `∃ e : G.edgeSet, c (φ.mapEdgeSet e) ≠ c e`. -/
def EdgeBreaks (c : G.EdgeLabeling K) (φ : G ≃g G) : Prop :=
  ¬ EdgePreserves c φ

lemma edgeBreaks_def (c : G.EdgeLabeling K) (φ : G ≃g G) :
    EdgeBreaks c φ = ¬ EdgePreserves c φ := rfl

@[simp, grind =]
lemma edgeBreaks_iff {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgeBreaks c φ ↔ ¬ EdgePreserves c φ := Iff.rfl

/-- An edge colouring `c` **breaks all small automorphisms** of `G`. -/
def BreaksSmallAuts (c : G.EdgeLabeling K) : Prop :=
  ∀ φ : G ≃g G, IsSmallAut G φ → EdgeBreaks c φ

lemma breaksSmallAuts_def (c : G.EdgeLabeling K) :
    BreaksSmallAuts c = ∀ φ : G ≃g G, IsSmallAut G φ → EdgeBreaks c φ := rfl

@[simp, grind =]
lemma breaksSmallAuts_iff {c : G.EdgeLabeling K} :
    BreaksSmallAuts c ↔ ∀ φ : G ≃g G, IsSmallAut G φ → EdgeBreaks c φ := Iff.rfl

/-- An edge colouring `c` **breaks all small automorphisms of the rooted graph** `(G, r)`. -/
def BreaksRootedSmallAuts (c : G.EdgeLabeling K) (r : V) : Prop :=
  ∀ φ : G ≃g G, FixesRoot G φ r → IsSmallAut G φ → EdgeBreaks c φ

lemma breaksRootedSmallAuts_def (c : G.EdgeLabeling K) (r : V) :
    BreaksRootedSmallAuts c r =
      ∀ φ : G ≃g G, FixesRoot G φ r → IsSmallAut G φ → EdgeBreaks c φ := rfl

@[simp, grind =]
lemma breaksRootedSmallAuts_iff {c : G.EdgeLabeling K} {r : V} :
    BreaksRootedSmallAuts c r ↔
      ∀ φ : G ≃g G, FixesRoot G φ r → IsSmallAut G φ → EdgeBreaks c φ :=
  Iff.rfl

/-- An edge colouring `c : G.EdgeLabeling K` is chosen **from the lists** `L : G.edgeSet → Set K`
if `c e ∈ L e` for every edge `e` of `G`. -/
def EdgeFromLists (c : G.EdgeLabeling K) (L : G.edgeSet → Set K) : Prop :=
  ∀ e : G.edgeSet, c e ∈ L e

lemma edgeFromLists_def (c : G.EdgeLabeling K) (L : G.edgeSet → Set K) :
    EdgeFromLists c L = ∀ e : G.edgeSet, c e ∈ L e := rfl

@[simp, grind =]
lemma edgeFromLists_iff {c : G.EdgeLabeling K} {L : G.edgeSet → Set K} :
    EdgeFromLists c L ↔ ∀ e : G.edgeSet, c e ∈ L e := Iff.rfl

end EdgeSymmetryBreaking

/-! ### 3. Small Distinguishing Index $D'_s(G)$ and Small List Distinguishing Index $D'_{l,s}(G)$ -/

section DistinguishingIndices

universe u
variable {V : Type u}

/-- `G` admits an edge colouring with `k` colours breaking every small automorphism of `G`. -/
def AdmitsSmallDistinguishingEdgeLabeling (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), BreaksSmallAuts c

lemma admitsSmallDistinguishingEdgeLabeling_def (G : SimpleGraph V) (k : ℕ) :
    AdmitsSmallDistinguishingEdgeLabeling G k =
      ∃ c : G.EdgeLabeling (Fin k), BreaksSmallAuts c := rfl

@[simp, grind =]
lemma admitsSmallDistinguishingEdgeLabeling_iff {G : SimpleGraph V} {k : ℕ} :
    AdmitsSmallDistinguishingEdgeLabeling G k ↔
      ∃ c : G.EdgeLabeling (Fin k), BreaksSmallAuts c := Iff.rfl

/-- The **small distinguishing index** $D'_s(G) \in \mathbb{N}_\infty$, defined as the least
`k : ℕ` (in `ℕ∞`, or `⊤` if none exists) for which `G` admits a `k`-colour edge colouring breaking
all small automorphisms of `G`. -/
noncomputable def smallDistinguishingIndex (G : SimpleGraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallDistinguishingEdgeLabeling G k})

lemma smallDistinguishingIndex_def (G : SimpleGraph V) :
    smallDistinguishingIndex G =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallDistinguishingEdgeLabeling G k}) := rfl

/-- `G` admits **$k$-list small-distinguishing edge colourings** if for every colour type `K` in
`Type u` and every edge-list assignment `L : G.edgeSet → Set K` with `k ≤ (L e).encard` on every
edge `e`, there exists an edge colouring from `L` breaking all small automorphisms of `G`. -/
def AdmitsSmallListDistinguishingEdgeLabeling (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃K : Type u⦄ (L : G.edgeSet → Set K),
    (∀ e : G.edgeSet, (k : ℕ∞) ≤ (L e).encard) →
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksSmallAuts c

lemma admitsSmallListDistinguishingEdgeLabeling_def (G : SimpleGraph V) (k : ℕ) :
    AdmitsSmallListDistinguishingEdgeLabeling G k =
      ∀ ⦃K : Type u⦄ (L : G.edgeSet → Set K),
        (∀ e : G.edgeSet, (k : ℕ∞) ≤ (L e).encard) →
        ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksSmallAuts c := rfl

@[simp, grind =]
lemma admitsSmallListDistinguishingEdgeLabeling_iff {G : SimpleGraph V} {k : ℕ} :
    AdmitsSmallListDistinguishingEdgeLabeling G k ↔
      ∀ ⦃K : Type u⦄ (L : G.edgeSet → Set K),
        (∀ e : G.edgeSet, (k : ℕ∞) ≤ (L e).encard) →
        ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksSmallAuts c := Iff.rfl

/-- The **small list distinguishing index** $D'_{l,s}(G) \in \mathbb{N}_\infty$, defined as the
least list size `k : ℕ` (in `ℕ∞`, or `⊤` if none exists) such that every assignment of lists of
size `k` to the edges of `G` admits an edge colouring breaking all small automorphisms of `G`. -/
noncomputable def smallListDistinguishingIndex (G : SimpleGraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallListDistinguishingEdgeLabeling G k})

lemma smallListDistinguishingIndex_def (G : SimpleGraph V) :
    smallListDistinguishingIndex G =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallListDistinguishingEdgeLabeling G k}) := rfl

end DistinguishingIndices

/-! ### 4. Total Colourings and List Total Colourings -/

section TotalSymmetryBreaking

universe u
variable {V : Type u} {K K' : Type*} {G : SimpleGraph V}

/-- A **total colouring** (or total labelling) of `G` with colours in `K` assigns a colour in `K`
to every vertex and every edge of `G`, represented as a map `(V ⊕ G.edgeSet) → K`. -/
def TotalLabeling (G : SimpleGraph V) (K : Type*) :=
  (V ⊕ G.edgeSet) → K

namespace TotalLabeling

/-- Construct a `TotalLabeling` from a vertex colouring `cV : V → K` and an edge colouring
`cE : G.EdgeLabeling K`. -/
def ofVertAndEdge (cV : V → K) (cE : G.EdgeLabeling K) : TotalLabeling G K :=
  Sum.elim cV cE

@[simp, grind =]
theorem ofVertAndEdge_inl (cV : V → K) (cE : G.EdgeLabeling K) (v : V) :
    ofVertAndEdge cV cE (Sum.inl v) = cV v := rfl

@[simp, grind =]
theorem ofVertAndEdge_inr (cV : V → K) (cE : G.EdgeLabeling K) (e : G.edgeSet) :
    ofVertAndEdge cV cE (Sum.inr e) = cE e := rfl

/-- Vertex component of a `TotalLabeling`. -/
def vertColoring (c : TotalLabeling G K) : V → K :=
  fun v ↦ c (Sum.inl v)

/-- Edge component of a `TotalLabeling`. -/
def edgeLabeling (c : TotalLabeling G K) : G.EdgeLabeling K :=
  fun e ↦ c (Sum.inr e)

@[simp]
theorem vertColoring_ofVertAndEdge (cV : V → K) (cE : G.EdgeLabeling K) :
    (ofVertAndEdge cV cE).vertColoring = cV := rfl

@[simp]
theorem edgeLabeling_ofVertAndEdge (cV : V → K) (cE : G.EdgeLabeling K) :
    (ofVertAndEdge cV cE).edgeLabeling = cE := rfl

/-- Canonical equivalence between `TotalLabeling G K` and `SimpleGraph.TotalWeighting G K`. -/
def equivTotalWeighting (G : SimpleGraph V) (K : Type*) :
    TotalLabeling G K ≃ G.TotalWeighting K where
  toFun c := ⟨c.vertColoring, c.edgeLabeling⟩
  invFun ω := ofVertAndEdge ω.vertex ω.edge
  left_inv c := funext fun x ↦ by rcases x with v | e <;> rfl
  right_inv ω := by ext <;> rfl

/-- Compose a `TotalLabeling` on the right with a map of colours. -/
def compRight (c : TotalLabeling G K) (f : K → K') : TotalLabeling G K' :=
  f ∘ c

@[simp]
theorem compRight_apply (c : TotalLabeling G K) (f : K → K') (x : V ⊕ G.edgeSet) :
    c.compRight f x = f (c x) := rfl

/-- Action of a graph automorphism `φ : G ≃g G` on `V ⊕ G.edgeSet`. -/
def mapTotalElem (φ : G ≃g G) : V ⊕ G.edgeSet → V ⊕ G.edgeSet
  | Sum.inl v => Sum.inl (φ v)
  | Sum.inr e => Sum.inr (φ.mapEdgeSet e)

@[simp]
theorem mapTotalElem_inl (φ : G ≃g G) (v : V) :
    mapTotalElem φ (Sum.inl v) = Sum.inl (φ v) := rfl

@[simp]
theorem mapTotalElem_inr (φ : G ≃g G) (e : G.edgeSet) :
    mapTotalElem φ (Sum.inr e) = Sum.inr (φ.mapEdgeSet e) := rfl

/-- A total colouring `c` **preserves** an automorphism `φ : G ≃g G` if both vertex colours and
edge colours are preserved by `φ`. -/
def Preserves (c : TotalLabeling G K) (φ : G ≃g G) : Prop :=
  ∀ x : V ⊕ G.edgeSet, c (mapTotalElem φ x) = c x

lemma preserves_def (c : TotalLabeling G K) (φ : G ≃g G) :
    c.Preserves φ = ∀ x : V ⊕ G.edgeSet, c (mapTotalElem φ x) = c x := rfl

@[simp, grind =]
lemma preserves_iff {c : TotalLabeling G K} {φ : G ≃g G} :
    c.Preserves φ ↔ ∀ x : V ⊕ G.edgeSet, c (mapTotalElem φ x) = c x := Iff.rfl

/-- A total colouring `c` **breaks** an automorphism `φ : G ≃g G` if `¬ c.Preserves φ`. -/
def Breaks (c : TotalLabeling G K) (φ : G ≃g G) : Prop :=
  ¬ c.Preserves φ

lemma breaks_def (c : TotalLabeling G K) (φ : G ≃g G) :
    c.Breaks φ = ¬ c.Preserves φ := rfl

@[simp, grind =]
lemma breaks_iff {c : TotalLabeling G K} {φ : G ≃g G} :
    c.Breaks φ ↔ ¬ c.Preserves φ := Iff.rfl

/-- A total colouring `c` **breaks all small automorphisms** of `G`. -/
def BreaksSmallAuts (c : TotalLabeling G K) : Prop :=
  ∀ φ : G ≃g G, IsSmallAut G φ → c.Breaks φ

lemma breaksSmallAuts_def (c : TotalLabeling G K) :
    c.BreaksSmallAuts = ∀ φ : G ≃g G, IsSmallAut G φ → c.Breaks φ := rfl

@[simp, grind =]
lemma breaksSmallAuts_iff {c : TotalLabeling G K} :
    c.BreaksSmallAuts ↔ ∀ φ : G ≃g G, IsSmallAut G φ → c.Breaks φ := Iff.rfl

/-- A total colouring `c` is chosen **from the lists** `L : (V ⊕ G.edgeSet) → Set K` if
`c x ∈ L x` for every `x : V ⊕ G.edgeSet`. -/
def FromLists (c : TotalLabeling G K) (L : (V ⊕ G.edgeSet) → Set K) : Prop :=
  ∀ x : V ⊕ G.edgeSet, c x ∈ L x

lemma fromLists_def (c : TotalLabeling G K) (L : (V ⊕ G.edgeSet) → Set K) :
    c.FromLists L = ∀ x : V ⊕ G.edgeSet, c x ∈ L x := rfl

@[simp, grind =]
lemma fromLists_iff {c : TotalLabeling G K} {L : (V ⊕ G.edgeSet) → Set K} :
    c.FromLists L ↔ ∀ x : V ⊕ G.edgeSet, c x ∈ L x := Iff.rfl

end TotalLabeling

/-- `G` admits a `k`-colour total colouring breaking every small automorphism of `G`. -/
def AdmitsSmallDistinguishingTotalLabeling (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : TotalLabeling G (Fin k), c.BreaksSmallAuts

lemma admitsSmallDistinguishingTotalLabeling_def (G : SimpleGraph V) (k : ℕ) :
    AdmitsSmallDistinguishingTotalLabeling G k =
      ∃ c : TotalLabeling G (Fin k), c.BreaksSmallAuts := rfl

@[simp, grind =]
lemma admitsSmallDistinguishingTotalLabeling_iff {G : SimpleGraph V} {k : ℕ} :
    AdmitsSmallDistinguishingTotalLabeling G k ↔
      ∃ c : TotalLabeling G (Fin k), c.BreaksSmallAuts := Iff.rfl

/-- The **small distinguishing total index** of `G`, defined as the least `k : ℕ` (in `ℕ∞`, or `⊤`
if none exists) for which `G` admits a `k`-colour total colouring breaking all small automorphisms
of `G`. -/
noncomputable def smallDistinguishingTotalIndex (G : SimpleGraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallDistinguishingTotalLabeling G k})

lemma smallDistinguishingTotalIndex_def (G : SimpleGraph V) :
    smallDistinguishingTotalIndex G =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallDistinguishingTotalLabeling G k}) := rfl

/-- `G` admits **$k$-list small-distinguishing total colourings** if every assignment of lists of
size at least `k` to the vertices and edges of `G` yields a total colouring breaking all small
automorphisms of `G`. -/
def AdmitsSmallListDistinguishingTotalLabeling (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃K : Type u⦄ (L : (V ⊕ G.edgeSet) → Set K),
    (∀ x : V ⊕ G.edgeSet, (k : ℕ∞) ≤ (L x).encard) →
    ∃ c : TotalLabeling G K, c.FromLists L ∧ c.BreaksSmallAuts

lemma admitsSmallListDistinguishingTotalLabeling_def (G : SimpleGraph V) (k : ℕ) :
    AdmitsSmallListDistinguishingTotalLabeling G k =
      ∀ ⦃K : Type u⦄ (L : (V ⊕ G.edgeSet) → Set K),
        (∀ x : V ⊕ G.edgeSet, (k : ℕ∞) ≤ (L x).encard) →
        ∃ c : TotalLabeling G K, c.FromLists L ∧ c.BreaksSmallAuts := rfl

@[simp, grind =]
lemma admitsSmallListDistinguishingTotalLabeling_iff {G : SimpleGraph V} {k : ℕ} :
    AdmitsSmallListDistinguishingTotalLabeling G k ↔
      ∀ ⦃K : Type u⦄ (L : (V ⊕ G.edgeSet) → Set K),
        (∀ x : V ⊕ G.edgeSet, (k : ℕ∞) ≤ (L x).encard) →
        ∃ c : TotalLabeling G K, c.FromLists L ∧ c.BreaksSmallAuts := Iff.rfl

/-- The **small list distinguishing total index** of `G`, defined as the least list size `k : ℕ`
(in `ℕ∞`, or `⊤` if none exists) for which every assignment of lists of size `k` to vertices and
edges of `G` yields a total colouring breaking all small automorphisms of `G`. -/
noncomputable def smallListDistinguishingTotalIndex (G : SimpleGraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallListDistinguishingTotalLabeling G k})

lemma smallListDistinguishingTotalIndex_def (G : SimpleGraph V) :
    smallListDistinguishingTotalIndex G =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | AdmitsSmallListDistinguishingTotalLabeling G k}) := rfl

end TotalSymmetryBreaking

/-! ### 5. Subgraph Local Finiteness -/

section LocalFiniteness

variable {V : Type*} {G : SimpleGraph V}

/-- Every induced subgraph `G.induce A` of a locally finite graph `G` is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteInduce [G.LocallyFinite] (A : Set V) :
    (G.induce A).LocallyFinite := fun u ↦
  have hfin : ((G.induce A).neighborSet u).Finite :=
    ((G.neighborFinset u.1).finite_toSet.preimage Subtype.coe_injective.injOn).subset
      fun w (hw : G.Adj u.1 w.1) ↦ Finset.mem_coe.mpr ((G.mem_neighborFinset u.1 w.1).mpr hw)
  @Fintype.ofFinite _ hfin

/-- Every connected component `C.toSimpleGraph` of a locally finite graph `G` is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteConnectedComponent [G.LocallyFinite]
    (C : G.ConnectedComponent) : C.toSimpleGraph.LocallyFinite :=
  locallyFiniteInduce C.supp

end LocalFiniteness

end Papers.arxiv_2306_12178
