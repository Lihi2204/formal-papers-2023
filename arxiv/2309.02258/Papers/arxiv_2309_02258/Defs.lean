module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Patrick Bachmann, Ignaz Rutter, Peter
   Stumpf, "On 3-Coloring Circle Graphs", arXiv:2309.02258, https://arxiv.org/abs/2309.02258.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Shared Definitions for "On 3-Coloring Circle Graphs"

This module defines the core combinatorial objects of Bachmann, Rutter, and Stumpf,
"On 3-Coloring Circle Graphs" (`arXiv:2309.02258`, Sections 1–3 and Appendices A–B), on top of
Mathlib's `SimpleGraph`, `SimpleGraph.Coloring`, and `SimpleGraph.cycleGraph`.

## Main definitions

- `ChordsAlternate`, `IsCircleChordPlacement`, `IsCircleChordGraph`: chord diagrams and circle
  graphs (Section 1, `main.tex:86`).
- `chordLo`, `chordHi`, `IsChordCrossing`, `IsBookEmbedding`, `BookEmbedding`,
  `edgeCrossingGraph`: `k`-page book embeddings with a fixed spine placement and the associated
  edge-crossing graph (Section 1, `main.tex:71-98`).
- `commonNeighborPairs`, `inducedCommonNeighborPairs`, `familyPairs`: non-adjacent vertex pairs
  sharing a common neighbor, $\mathcal{P}(H)$ and $\mathcal{P}(\mathcal{G})$
  (Section 2, `main.tex:129-148`).
- `sameColor`, `IsRealizable`, `IsConsistent`: auxiliary coloring functions
  $c_{\mathrm{aux}} : \mathcal{D} \to \mathrm{Bool}$, realizability by a 3-coloring, and
  consistency with respect to a family of induced subgraphs (Section 2, `main.tex:133-148`).
- `pawGraph` ($G_{\tailtriangle}$) and `diamondGraph` ($G_{\boxslash}$): canonical 4-vertex
  important-subgraph templates complementing `SimpleGraph.cycleGraph 4` ($G_{\square}$) and
  `SimpleGraph.cycleGraph k` ($G_{\pentagon}$, $G_{\bigcirc}$) (Section 2, `main.tex:159-172`).
- `Encases`, `DirectlyEncases`, `inLiteralLevel`, `peeledUpTo`, `peelingLevel`: chord encasing,
  direct encasing, the literal recursive level sets (`main.tex:209-213`), and the unique peeling
  (maximum-depth) level partition (`main.tex:238, 250, 471, 530, 603`).
- `importantSubgraphsExt`, `importantSubgraphsThesis`: Unger's families of important subgraphs for
  the extended-abstract definition (`main.tex:215-220`) and the PhD-thesis definition
  (`main.tex:352-361, 597-641`).

## Main results

- `isRealizable_of_coloring`, `isConsistent_of_coloring`: every 3-coloring of `G` yields a
  consistent auxiliary coloring function for any family of induced subgraphs.
- `exists_consistent_iff_exists_total`: reduction of consistent auxiliary coloring functions on
  `familyPairs G 𝒢` to total Boolean assignments on `Sym2 V`.
- `peelingLevel_disjoint`, `exists_peelingLevel_of_finite`: `peelingLevel` partitions any finite
  vertex set under a strict order.
-/

public section

namespace Papers.arxiv_2309_02258

open SimpleGraph

/-! ### 1. Chord Diagrams, Circle Graphs, and Book Embeddings (Section 1) -/

section ChordDiagrams

variable {V W α β : Type*}

/-- Two endpoint pairs `(a₁, b₁)` and `(a₂, b₂)` in an ordered type *alternate* if
`a₁ < a₂ < b₁ < b₂` or `a₂ < a₁ < b₂ < b₁` (`main.tex:45-46, 86`). -/
def ChordsAlternate [LT α] (a₁ b₁ a₂ b₂ : α) : Prop :=
  (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)

/-- Logical characterization of `ChordsAlternate`. -/
theorem chordsAlternate_iff [LT α] {a₁ b₁ a₂ b₂ : α} :
    ChordsAlternate a₁ b₁ a₂ b₂ ↔
      (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) :=
  Iff.rfl

/-- Symmetry of `ChordsAlternate`. -/
theorem chordsAlternate_symm [LT α] {a₁ b₁ a₂ b₂ : α} (h : ChordsAlternate a₁ b₁ a₂ b₂) :
    ChordsAlternate a₂ b₂ a₁ b₁ :=
  Or.symm h

/-- Decidability of `ChordsAlternate`. -/
instance instDecidableChordsAlternate [LT α] [DecidableRel ((· < ·) : α → α → Prop)]
    (a₁ b₁ a₂ b₂ : α) : Decidable (ChordsAlternate a₁ b₁ a₂ b₂) :=
  inferInstanceAs
    (Decidable ((a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)))

/-- A rolled-out *chord diagram* (circle-chord placement) of `G` into `α`: each vertex `u` is
represented by a chord `(l u, r u)` with `l u < r u`, all `2 |V|` endpoints are pairwise distinct,
and distinct vertices `u ≠ v` are adjacent iff their chords alternate (`main.tex:86, 181-184`). -/
def IsCircleChordPlacement [LT α] (G : SimpleGraph V) (l r : V → α) : Prop :=
  (∀ u : V, l u < r u) ∧
  Function.Injective (Sum.elim l r) ∧
  ∀ u v : V, u ≠ v → (G.Adj u v ↔ ChordsAlternate (l u) (r u) (l v) (r v))

/-- Logical characterization of `IsCircleChordPlacement`. -/
theorem isCircleChordPlacement_iff [LT α] {G : SimpleGraph V} {l r : V → α} :
    IsCircleChordPlacement G l r ↔
      (∀ u : V, l u < r u) ∧
      Function.Injective (Sum.elim l r) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ ChordsAlternate (l u) (r u) (l v) (r v)) :=
  Iff.rfl

/-- Pushing forward a circle-chord placement along a strictly monotone map on endpoints. -/
theorem IsCircleChordPlacement.comp_strictMono [LinearOrder α] [Preorder β] {G : SimpleGraph V}
    {l r : V → α} (h : IsCircleChordPlacement G l r) {g : α → β} (hg : StrictMono g) :
    IsCircleChordPlacement G (g ∘ l) (g ∘ r) := by
  have hcomp : Sum.elim (g ∘ l) (g ∘ r) = g ∘ Sum.elim l r := by
    ext (u | u) <;> rfl
  refine ⟨fun u ↦ hg (h.1 u), hcomp ▸ hg.injective.comp h.2.1, fun u v hne ↦ ?_⟩
  rw [h.2.2 u v hne]
  simp only [ChordsAlternate, Function.comp_apply, hg.lt_iff_lt]

/-- Pulling back a circle-chord placement along a graph embedding `f : H ↪g G`. -/
theorem IsCircleChordPlacement.comap_embedding [LT α] {G : SimpleGraph V} {H : SimpleGraph W}
    {l r : V → α} (h : IsCircleChordPlacement G l r) (f : H ↪g G) :
    IsCircleChordPlacement H (l ∘ f) (r ∘ f) := by
  have hcomp : Sum.elim (l ∘ f) (r ∘ f) = Sum.elim l r ∘ Sum.map f f := by
    ext (w | w) <;> rfl
  refine ⟨fun w ↦ h.1 (f w), hcomp ▸ h.2.1.comp (f.injective.sumMap f.injective), fun u v hne ↦ ?_⟩
  rw [← f.map_adj_iff, h.2.2 (f u) (f v) (f.injective.ne hne)]
  rfl

/-- A simple graph `G` is a *circle graph* if it admits a chord diagram placement into `ℝ`
(`main.tex:86`). -/
def IsCircleChordGraph (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, IsCircleChordPlacement G l r

/-- Any finite graph with a circle-chord placement into a linear order `α` is a circle graph. -/
theorem isCircleChordGraph_of_placement_linearOrder [Finite V] [LinearOrder α]
    {G : SimpleGraph V} {l r : V → α} (h : IsCircleChordPlacement G l r) :
    IsCircleChordGraph G := by
  classical
  have := Fintype.ofFinite V
  let f : V ⊕ V → α := Sum.elim l r
  let s : Finset α := Finset.univ.image f
  let eOrd : s ≃o Fin s.card := (s.orderIsoOfFin rfl).symm
  let g : V ⊕ V → ℝ :=
    fun x ↦ ((eOrd ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ : Fin s.card) : ℕ)
  have hg_lt : ∀ x y : V ⊕ V, g x < g y ↔ f x < f y := by
    intro x y
    simp only [g, Nat.cast_lt, Fin.val_fin_lt, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  refine ⟨fun u ↦ g (.inl u), fun u ↦ g (.inr u), fun u ↦ (hg_lt (.inl u) (.inr u)).mpr (h.1 u),
    fun x y heq ↦ ?_, fun u v hne ↦ ?_⟩
  · have hxeq : ∀ z, Sum.elim (fun u ↦ g (.inl u)) (fun u ↦ g (.inr u)) z = g z := by
      rintro (u | u) <;> rfl
    rw [hxeq, hxeq] at heq
    have hfin : eOrd ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ =
        eOrd ⟨f y, Finset.mem_image_of_mem f (Finset.mem_univ y)⟩ :=
      Fin.ext (Nat.cast_injective heq)
    exact h.2.1 (congrArg Subtype.val (eOrd.injective hfin))
  · rw [h.2.2 u v hne]
    simp only [ChordsAlternate, hg_lt]
    rfl

/-- Lower endpoint of a chord `e : Sym2 V` with respect to a spine placement `pos : V → α`. -/
def chordLo [LinearOrder α] (pos : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun u v ↦ min (pos u) (pos v), fun _ _ ↦ min_comm _ _⟩

/-- Evaluation of `chordLo` on a pair `s(u, v)`. -/
@[simp]
theorem chordLo_mk [LinearOrder α] (pos : V → α) (u v : V) :
    chordLo pos s(u, v) = min (pos u) (pos v) :=
  Sym2.lift_mk _ _ _

/-- Upper endpoint of a chord `e : Sym2 V` with respect to a spine placement `pos : V → α`. -/
def chordHi [LinearOrder α] (pos : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun u v ↦ max (pos u) (pos v), fun _ _ ↦ max_comm _ _⟩

/-- Evaluation of `chordHi` on a pair `s(u, v)`. -/
@[simp]
theorem chordHi_mk [LinearOrder α] (pos : V → α) (u v : V) :
    chordHi pos s(u, v) = max (pos u) (pos v) :=
  Sym2.lift_mk _ _ _

/-- Two chords `e₁, e₂ : Sym2 V` *cross* under a spine placement `pos : V → α` if their endpoint
intervals strictly alternate (`main.tex:72-73, 91-93`). -/
def IsChordCrossing [LinearOrder α] (pos : V → α) (e₁ e₂ : Sym2 V) : Prop :=
  ChordsAlternate (chordLo pos e₁) (chordHi pos e₁) (chordLo pos e₂) (chordHi pos e₂)

/-- Logical characterization of `IsChordCrossing`. -/
theorem isChordCrossing_iff [LinearOrder α] {pos : V → α} {e₁ e₂ : Sym2 V} :
    IsChordCrossing pos e₁ e₂ ↔
      ChordsAlternate (chordLo pos e₁) (chordHi pos e₁) (chordLo pos e₂) (chordHi pos e₂) :=
  Iff.rfl

/-- Symmetry of `IsChordCrossing`. -/
theorem isChordCrossing_symm [LinearOrder α] {pos : V → α} {e₁ e₂ : Sym2 V}
    (h : IsChordCrossing pos e₁ e₂) : IsChordCrossing pos e₂ e₁ :=
  chordsAlternate_symm h

/-- Irreflexivity of `IsChordCrossing`. -/
theorem isChordCrossing_irrefl [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    ¬ IsChordCrossing pos e e := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h

/-- An assignment `page : G.edgeSet → Fin k` of edges of `G` to `k` pages is a valid *`k`-page book
embedding* with respect to the spine placement `pos : V → α` if no two crossing edges receive the
same page (`main.tex:71-73`). -/
def IsBookEmbedding [LinearOrder α] (G : SimpleGraph V) (pos : V → α) {k : ℕ}
    (page : G.edgeSet → Fin k) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, IsChordCrossing pos e₁.1 e₂.1 → page e₁ ≠ page e₂

/-- Logical characterization of `IsBookEmbedding`. -/
theorem isBookEmbedding_iff [LinearOrder α] {G : SimpleGraph V} {pos : V → α} {k : ℕ}
    {page : G.edgeSet → Fin k} :
    IsBookEmbedding G pos page ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, IsChordCrossing pos e₁.1 e₂.1 → page e₁ ≠ page e₂ :=
  Iff.rfl

/-- A bundled `k`-page book embedding of `G` with fixed spine placement `pos : V → α`
(`main.tex:71-73, 88-98`). -/
@[ext]
structure BookEmbedding [LinearOrder α] (G : SimpleGraph V) (pos : V → α) (k : ℕ) where
  /-- Assignment of each edge of `G` to one of the `k` pages. -/
  page : G.edgeSet → Fin k
  /-- Crossing edges are placed on distinct pages. -/
  noncrossing : IsBookEmbedding G pos page

/-- The *edge-crossing graph* of `G` with respect to a spine placement `pos : V → α`: its vertices
are the edges `G.edgeSet`, and two edges are adjacent iff their endpoints alternate in `pos`-order
(`main.tex:90-93`). -/
def edgeCrossingGraph [LinearOrder α] (G : SimpleGraph V) (pos : V → α) :
    SimpleGraph G.edgeSet where
  Adj e₁ e₂ := IsChordCrossing pos e₁.1 e₂.1
  symm := ⟨fun _ _ h ↦ isChordCrossing_symm h⟩
  loopless := ⟨fun e ↦ isChordCrossing_irrefl pos e.1⟩

/-- Adjacency in `edgeCrossingGraph G pos` is chord crossing under `pos`. -/
@[simp]
theorem edgeCrossingGraph_adj [LinearOrder α] {G : SimpleGraph V} {pos : V → α}
    {e₁ e₂ : G.edgeSet} :
    (edgeCrossingGraph G pos).Adj e₁ e₂ ↔ IsChordCrossing pos e₁.1 e₂.1 :=
  Iff.rfl

end ChordDiagrams

/-! ### 2. Auxiliary Coloring Functions and Consistency (Section 2) -/

section AuxiliaryColoring

variable {V W : Type*}

/-- The set $\mathcal{P}(H)$ of unordered pairs of distinct non-adjacent vertices of `H` that share
a common neighbor (`main.tex:129-132`). -/
def commonNeighborPairs (H : SimpleGraph V) : Set (Sym2 V) :=
  {p | ∃ u v : V, p = s(u, v) ∧ u ≠ v ∧ ¬ H.Adj u v ∧ ∃ w : V, H.Adj u w ∧ H.Adj v w}

/-- Membership of `s(u, v)` in `commonNeighborPairs H`. -/
theorem mem_commonNeighborPairs_mk {H : SimpleGraph V} {u v : V} :
    s(u, v) ∈ commonNeighborPairs H ↔
      u ≠ v ∧ ¬ H.Adj u v ∧ ∃ w : V, H.Adj u w ∧ H.Adj v w := by
  constructor
  · rintro ⟨a, b, hab, hne, hnadj, w, haw, hbw⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, hnadj, w, haw, hbw⟩
    · exact ⟨hne.symm, fun h ↦ hnadj h.symm, w, hbw, haw⟩
  · rintro ⟨hne, hnadj, w, huw, hvw⟩
    exact ⟨u, v, rfl, hne, hnadj, w, huw, hvw⟩

/-- Graph isomorphisms preserve `commonNeighborPairs`. -/
theorem map_mem_commonNeighborPairs_iff {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') {p : Sym2 V} :
    p.map e ∈ commonNeighborPairs H' ↔ p ∈ commonNeighborPairs H := by
  induction p using Sym2.ind with
  | _ u v =>
    change s(e u, e v) ∈ commonNeighborPairs H' ↔ s(u, v) ∈ commonNeighborPairs H
    simp only [mem_commonNeighborPairs_mk, e.injective.ne_iff, e.map_adj_iff]
    constructor
    · rintro ⟨hne, hnadj, w', hw1, hw2⟩
      exact ⟨hne, hnadj, e.symm w',
        e.map_adj_iff.mp (by simpa only [e.apply_symm_apply] using hw1),
        e.map_adj_iff.mp (by simpa only [e.apply_symm_apply] using hw2)⟩
    · rintro ⟨hne, hnadj, w, hw1, hw2⟩
      exact ⟨hne, hnadj, e w, e.map_adj_iff.mpr hw1, e.map_adj_iff.mpr hw2⟩

/-- The pairs $\mathcal{P}(G[S])$ of an induced subgraph `G.induce S`, viewed inside `Sym2 V`. -/
def inducedCommonNeighborPairs (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  Sym2.map Subtype.val '' commonNeighborPairs (G.induce S)

/-- Membership of `s(u, v)` in `inducedCommonNeighborPairs G S`. -/
theorem mem_inducedCommonNeighborPairs_mk {G : SimpleGraph V} {S : Set V} {u v : V} :
    s(u, v) ∈ inducedCommonNeighborPairs G S ↔
      u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w ∈ S, G.Adj u w ∧ G.Adj v w := by
  constructor
  · rintro ⟨p, hp, hmap⟩
    induction p using Sym2.ind with
    | _ a b =>
      change s((a : V), (b : V)) = s(u, v) at hmap
      rw [mem_commonNeighborPairs_mk] at hp
      rcases hp with ⟨hne, hnadj, w, haw, hbw⟩
      have hab : (a : V) ≠ b := fun h ↦ hne (Subtype.ext h)
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a.2, b.2, hab, hnadj, w.1, w.2, haw, hbw⟩
      · exact ⟨b.2, a.2, hab.symm, fun h ↦ hnadj h.symm, w.1, w.2, hbw, haw⟩
  · rintro ⟨hu, hv, hne, hnadj, w, hw, huw, hvw⟩
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    rw [mem_commonNeighborPairs_mk]
    exact ⟨fun h ↦ hne (congrArg Subtype.val h), hnadj, ⟨w, hw⟩, huw, hvw⟩

/-- The domain $\mathcal{P}(\mathcal{G}) = \bigcup_{S \in \mathcal{G}} \mathcal{P}(G[S])$ for a
family `𝒢` of induced vertex subsets (`main.tex:141-143`). -/
def familyPairs (G : SimpleGraph V) (𝒢 : Set (Set V)) : Set (Sym2 V) :=
  ⋃ S ∈ 𝒢, inducedCommonNeighborPairs G S

/-- Membership of a pair in `familyPairs G 𝒢`. -/
theorem mem_familyPairs_iff {G : SimpleGraph V} {𝒢 : Set (Set V)} {p : Sym2 V} :
    p ∈ familyPairs G 𝒢 ↔ ∃ S ∈ 𝒢, p ∈ inducedCommonNeighborPairs G S := by
  simp only [familyPairs, Set.mem_iUnion, exists_prop]

/-- Predicate asserting that the two vertices of an unordered pair `p : Sym2 V` receive the same
color under `col : V → γ`. -/
def sameColor {γ : Type*} (col : V → γ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ col u = col v, fun _ _ ↦ propext eq_comm⟩

/-- Evaluation of `sameColor` on a pair `s(u, v)`. -/
@[simp]
theorem sameColor_mk {γ : Type*} (col : V → γ) (u v : V) :
    sameColor col s(u, v) ↔ col u = col v :=
  Iff.rfl

/-- An auxiliary coloring function `caux : D → Bool` on `D ⊆ commonNeighborPairs H` is *realizable*
for `H` if there exists a 3-coloring `col : H.Coloring (Fin 3)` such that `col x = col y` if and
only if `caux {x, y} = true` for every `{x, y} ∈ D` (`main.tex:136-139`). -/
def IsRealizable (H : SimpleGraph V) (D : Set (Sym2 V)) (caux : D → Bool) : Prop :=
  ∃ col : H.Coloring (Fin 3), ∀ p : D, sameColor col p.1 ↔ caux p = true

/-- Logical characterization of `IsRealizable`. -/
theorem isRealizable_iff {H : SimpleGraph V} {D : Set (Sym2 V)} {caux : D → Bool} :
    IsRealizable H D caux ↔
      ∃ col : H.Coloring (Fin 3), ∀ p : D, sameColor col p.1 ↔ caux p = true :=
  Iff.rfl

/-- Transport of `IsRealizable` along a graph isomorphism `e : H ≃g H'`. -/
theorem isRealizable_congr {H : SimpleGraph V} {H' : SimpleGraph W} (e : H ≃g H')
    {f : Sym2 W → Bool} :
    IsRealizable H (commonNeighborPairs H) (fun p ↦ f (p.1.map e)) ↔
      IsRealizable H' (commonNeighborPairs H') (fun p ↦ f p.1) := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨col.comap e.symm.toHom, fun p ↦ ?_⟩
    have hpre : p.1.map e.symm ∈ commonNeighborPairs H := by
      rw [← map_mem_commonNeighborPairs_iff e]
      have hid : (p.1.map e.symm).map e = p.1 := by
        rw [Sym2.map_map]
        have hcomp : (e : V → W) ∘ (e.symm : W → V) = id := by
          ext x
          exact e.apply_symm_apply x
        rw [hcomp, Sym2.map_id]
        rfl
      rw [hid]
      exact p.2
    have h := hcol ⟨p.1.map e.symm, hpre⟩
    rcases p with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v =>
      change col (e.symm u) = col (e.symm v) ↔ f s(u, v) = true
      have h' : col (e.symm u) = col (e.symm v) ↔ f s(e (e.symm u), e (e.symm v)) = true := h
      rw [e.apply_symm_apply, e.apply_symm_apply] at h'
      exact h'
  · rintro ⟨col, hcol⟩
    refine ⟨col.comap e.toHom, fun p ↦ ?_⟩
    have hmem : p.1.map e ∈ commonNeighborPairs H' := (map_mem_commonNeighborPairs_iff e).mpr p.2
    have h := hcol ⟨p.1.map e, hmem⟩
    rcases p with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v => exact h

/-- An auxiliary coloring function `caux : familyPairs G 𝒢 → Bool` is *consistent* with respect to
the family `𝒢` of induced subgraphs of `G` if its restriction to each `S ∈ 𝒢` is realizable for
`G.induce S` (`main.tex:144-148`). -/
def IsConsistent (G : SimpleGraph V) (𝒢 : Set (Set V)) (caux : familyPairs G 𝒢 → Bool) : Prop :=
  ∀ S (hS : S ∈ 𝒢),
    IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
      (fun p ↦ caux ⟨p.1.map Subtype.val, Set.mem_biUnion hS (Set.mem_image_of_mem _ p.2)⟩)

/-- Every 3-coloring `col` of `H` realizes the auxiliary coloring function recording equal colors
on any domain `D`. -/
theorem isRealizable_of_coloring (H : SimpleGraph V) (D : Set (Sym2 V))
    (col : H.Coloring (Fin 3)) :
    IsRealizable H D
      (fun p ↦ Sym2.lift ⟨fun u v ↦ decide (col u = col v),
        fun _ _ ↦ by simp [eq_comm]⟩ p.1) := by
  refine ⟨col, fun p ↦ ?_⟩
  rcases p with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ u v => simp

/-- Every 3-coloring of `G` induces a consistent auxiliary coloring function with respect to any
family `𝒢` of induced subgraphs (`main.tex:153-154`, easy direction). -/
theorem isConsistent_of_coloring (G : SimpleGraph V) (𝒢 : Set (Set V))
    (col : G.Coloring (Fin 3)) :
    ∃ caux : familyPairs G 𝒢 → Bool, IsConsistent G 𝒢 caux := by
  let f : Sym2 V → Bool :=
    Sym2.lift ⟨fun u v ↦ decide (col u = col v), fun _ _ ↦ by simp [eq_comm]⟩
  refine ⟨fun p ↦ f p.1, fun S _ ↦ ?_⟩
  refine ⟨col.comap (SimpleGraph.Embedding.induce S).toHom, fun p ↦ ?_⟩
  rcases p with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ u v => simp [f]

/-- Existence of a consistent auxiliary coloring function on `familyPairs G 𝒢` is equivalent to
existence of a total Boolean assignment `f : Sym2 V → Bool` realizable on every `S ∈ 𝒢`. -/
theorem exists_consistent_iff_exists_total (G : SimpleGraph V) (𝒢 : Set (Set V)) :
    (∃ caux : familyPairs G 𝒢 → Bool, IsConsistent G 𝒢 caux) ↔
      ∃ f : Sym2 V → Bool, ∀ S ∈ 𝒢,
        IsRealizable (G.induce S) (commonNeighborPairs (G.induce S))
          (fun p ↦ f (p.1.map Subtype.val)) := by
  classical
  constructor
  · rintro ⟨caux, hcaux⟩
    refine ⟨fun p ↦ if hp : p ∈ familyPairs G 𝒢 then caux ⟨p, hp⟩ else false, fun S hS ↦ ?_⟩
    have h := hcaux S hS
    convert h using 1
    ext p
    have hp : p.1.map Subtype.val ∈ familyPairs G 𝒢 :=
      Set.mem_biUnion hS (Set.mem_image_of_mem _ p.2)
    simp [hp]
  · rintro ⟨f, hf⟩
    exact ⟨fun p ↦ f p.1, fun S hS ↦ hf S hS⟩

end AuxiliaryColoring

/-! ### 3. Important Subgraph Templates (Section 2) -/

section Templates

/-- The 4-vertex paw graph $G_{\tailtriangle}$: a triangle `{1, 2, 3}` with pendant vertex `0`
adjacent only to `1` (`main.tex:160, 478-481`). -/
@[expose] def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ v ∧ u ≠ 0 ∧ v ≠ 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, hu, hv⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨hne.symm, hv, hu⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨hne, _, _⟩
    · exact absurd (h0.symm.trans h1) (by decide)
    · exact absurd (h0.symm.trans h1) (by decide)
    · exact hne rfl⟩

/-- Decidable adjacency for `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u ≠ v ∧ u ≠ 0 ∧ v ≠ 0)))

/-- The 4-vertex diamond graph $G_{\boxslash} = K_4 - e$: two triangles sharing the edge `{1, 2}`,
with unique non-adjacent pair `{0, 3}` (`main.tex:161, 512`). -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, fun h' ↦ h ?_⟩
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `diamondGraph`. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

/-- The non-adjacent common-neighbor pairs of `pawGraph` are `{0, 2}` and `{0, 3}`. -/
theorem mem_commonNeighborPairs_pawGraph {p : Sym2 (Fin 4)} :
    p ∈ commonNeighborPairs pawGraph ↔ p = s(0, 2) ∨ p = s(0, 3) := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [mem_commonNeighborPairs_mk]
    fin_cases u <;> fin_cases v <;> decide

/-- The unique non-adjacent common-neighbor pair of `diamondGraph` is `{0, 3}`. -/
theorem mem_commonNeighborPairs_diamondGraph {p : Sym2 (Fin 4)} :
    p ∈ commonNeighborPairs diamondGraph ↔ p = s(0, 3) := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [mem_commonNeighborPairs_mk]
    fin_cases u <;> fin_cases v <;> decide

/-- The non-adjacent common-neighbor pairs of `cycleGraph 4` ($G_{\square}$) are `{0, 2}` and
`{1, 3}`. -/
theorem mem_commonNeighborPairs_cycleGraph_four {p : Sym2 (Fin 4)} :
    p ∈ commonNeighborPairs (SimpleGraph.cycleGraph 4) ↔ p = s(0, 2) ∨ p = s(1, 3) := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [mem_commonNeighborPairs_mk]
    fin_cases u <;> fin_cases v <;> decide

end Templates

/-! ### 4. Chord Encasing, Levels, and Important Subgraphs (Sections 2–3, Appendices A–B) -/

section ChordLevels

variable {V α : Type*}

/-- Chord `u` *encases* chord `v` in a placement `(l, r)` if both endpoints of `v` lie strictly
between the endpoints of `u` (`main.tex:194-195`). -/
def Encases [LT α] (l r : V → α) (u v : V) : Prop :=
  l u < l v ∧ r v < r u

/-- Logical characterization of `Encases`. -/
theorem encases_iff [LT α] {l r : V → α} {u v : V} :
    Encases l r u v ↔ l u < l v ∧ r v < r u :=
  Iff.rfl

/-- Decidability of `Encases`. -/
instance instDecidableRelEncases [LT α] [DecidableRel ((· < ·) : α → α → Prop)] (l r : V → α) :
    DecidableRel (Encases l r) :=
  fun u v ↦ inferInstanceAs (Decidable (l u < l v ∧ r v < r u))

/-- `Encases` is asymmetric for any preorder on endpoints. -/
theorem encases_asymm [Preorder α] {l r : V → α} {u v : V} (h : Encases l r u v) :
    ¬ Encases l r v u :=
  fun h' ↦ lt_asymm h.1 h'.1

/-- `Encases` is transitive for any preorder on endpoints. -/
theorem encases_trans [Preorder α] {l r : V → α} {u v w : V}
    (huv : Encases l r u v) (hvw : Encases l r v w) : Encases l r u w :=
  ⟨huv.1.trans hvw.1, hvw.2.trans huv.2⟩

/-- `Encases` is irreflexive for any preorder on endpoints. -/
theorem encases_irrefl [Preorder α] (l r : V → α) (u : V) : ¬ Encases l r u u :=
  fun h ↦ lt_irrefl _ h.1

/-- Chord `u` *directly encases* chord `v` if `u` encases `v` and no intermediate chord `w` is
encased by `u` while encasing `v` (`main.tex:195-198`). -/
def DirectlyEncases [LT α] (l r : V → α) (u v : V) : Prop :=
  Encases l r u v ∧ ∀ w : V, ¬ (Encases l r u w ∧ Encases l r w v)

/-- Logical characterization of `DirectlyEncases`. -/
theorem directlyEncases_iff [LT α] {l r : V → α} {u v : V} :
    DirectlyEncases l r u v ↔ Encases l r u v ∧ ∀ w : V, ¬ (Encases l r u w ∧ Encases l r w v) :=
  Iff.rfl

/-- Decidability of `DirectlyEncases` on a finite vertex type. -/
instance instDecidableRelDirectlyEncases [Fintype V] [LT α]
    [DecidableRel ((· < ·) : α → α → Prop)] (l r : V → α) :
    DecidableRel (DirectlyEncases l r) :=
  fun u v ↦ inferInstanceAs
    (Decidable (Encases l r u v ∧ ∀ w : V, ¬ (Encases l r u w ∧ Encases l r w v)))

/-- Literal recursive level sets from `main.tex:209-213`: level `1` consists of un-encased chords,
and level `l + 1` consists of chords directly encased by some chord in level `l` (indexed with
level `0 = ∅` so 1-based paper indices match verbatim). -/
def inLiteralLevel [LT α] (l r : V → α) : ℕ → Set V
  | 0 => ∅
  | 1 => {v | ∀ u : V, ¬ Encases l r u v}
  | k + 2 => {v | ∃ u ∈ inLiteralLevel l r (k + 1), DirectlyEncases l r u v}

/-- `inLiteralLevel l r 0` is empty. -/
@[simp]
theorem inLiteralLevel_zero [LT α] (l r : V → α) : inLiteralLevel l r 0 = ∅ := by rfl

/-- Membership in `inLiteralLevel l r 1`. -/
theorem mem_inLiteralLevel_one [LT α] {l r : V → α} {v : V} :
    v ∈ inLiteralLevel l r 1 ↔ ∀ u : V, ¬ Encases l r u v :=
  Iff.rfl

/-- Membership in `inLiteralLevel l r (k + 2)`. -/
theorem mem_inLiteralLevel_add_two [LT α] {l r : V → α} {k : ℕ} {v : V} :
    v ∈ inLiteralLevel l r (k + 2) ↔
      ∃ u ∈ inLiteralLevel l r (k + 1), DirectlyEncases l r u v :=
  Iff.rfl

/-- Cumulative chords peeled in the first `k` rounds: `peeledUpTo l r 0 = ∅`, and a chord enters
`peeledUpTo l r (k + 1)` once all chords encasing it belong to `peeledUpTo l r k`. -/
def peeledUpTo [LT α] (l r : V → α) : ℕ → Set V
  | 0 => ∅
  | k + 1 => {v | v ∈ peeledUpTo l r k ∨ ∀ u : V, Encases l r u v → u ∈ peeledUpTo l r k}

/-- `peeledUpTo l r 0` is empty. -/
@[simp]
theorem peeledUpTo_zero [LT α] (l r : V → α) : peeledUpTo l r 0 = ∅ := by rfl

/-- Membership in `peeledUpTo l r (k + 1)`. -/
theorem mem_peeledUpTo_succ [LT α] {l r : V → α} {k : ℕ} {v : V} :
    v ∈ peeledUpTo l r (k + 1) ↔
      v ∈ peeledUpTo l r k ∨ ∀ u : V, Encases l r u v → u ∈ peeledUpTo l r k :=
  Iff.rfl

/-- Monotonicity of `peeledUpTo` in the round index. -/
theorem peeledUpTo_mono [LT α] (l r : V → α) {i j : ℕ} (hij : i ≤ j) :
    peeledUpTo l r i ⊆ peeledUpTo l r j := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    intro v hv
    exact Or.inl (ih hv)

/-- Peeling (maximum-depth) level partition: level `0 = ∅`, and level `k + 1` consists of chords
peeled in round `k + 1` but not earlier. This assigns each chord a unique level (matching the
level-coloring and level-size properties used in `main.tex:238, 250, 471, 530, 603`). -/
def peelingLevel [LT α] (l r : V → α) : ℕ → Set V
  | 0 => ∅
  | k + 1 => peeledUpTo l r (k + 1) \ peeledUpTo l r k

/-- `peelingLevel l r 0` is empty. -/
@[simp]
theorem peelingLevel_zero [LT α] (l r : V → α) : peelingLevel l r 0 = ∅ := by rfl

/-- Membership in `peelingLevel l r (k + 1)`. -/
theorem mem_peelingLevel_succ [LT α] {l r : V → α} {k : ℕ} {v : V} :
    v ∈ peelingLevel l r (k + 1) ↔
      v ∈ peeledUpTo l r (k + 1) ∧ v ∉ peeledUpTo l r k :=
  Iff.rfl

/-- `peelingLevel l r 1` coincides with `inLiteralLevel l r 1` (un-encased chords). -/
theorem peelingLevel_one_eq [LT α] (l r : V → α) :
    peelingLevel l r 1 = inLiteralLevel l r 1 := by
  ext v
  simp only [peelingLevel, peeledUpTo, inLiteralLevel, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, false_or, not_false_eq_true, and_true, imp_false]

/-- Distinct peeling levels are pairwise disjoint. -/
theorem peelingLevel_disjoint [LT α] (l r : V → α) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (peelingLevel l r i) (peelingLevel l r j) := by
  rw [Set.disjoint_left]
  intro v hvi hvj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · cases j with
    | zero => exact False.elim hvj
    | succ k =>
      cases i with
      | zero => exact False.elim hvi
      | succ m =>
        exact hvj.2 (peeledUpTo_mono l r (Nat.lt_succ_iff.mp hlt) hvi.1)
  · cases i with
    | zero => exact False.elim hvi
    | succ k =>
      cases j with
      | zero => exact False.elim hvj
      | succ m =>
        exact hvi.2 (peeledUpTo_mono l r (Nat.lt_succ_iff.mp hgt) hvj.1)

/-- Every vertex of a finite chord diagram belongs to some peeling level `k ≥ 1`. -/
theorem exists_peelingLevel_of_finite [Finite V] [Preorder α] (l r : V → α) (v : V) :
    ∃ k ≥ 1, v ∈ peelingLevel l r k := by
  classical
  have hwf : WellFounded (Encases l r) := by
    have hlt : WellFounded (fun a b : V ↦ l a < l b) := by
      have := Fintype.ofFinite V
      exact Finite.wellFounded_of_trans_of_irrefl (fun a b : V ↦ l a < l b)
    exact Subrelation.wf (fun h ↦ h.1) hlt
  have hpeel : ∀ x : V, ∃ m : ℕ, x ∈ peeledUpTo l r m := by
    intro x
    induction x using hwf.induction with
    | h x ih =>
      have hfin : {u : V | Encases l r u x}.Finite := Set.toFinite _
      let f : V → ℕ := fun u ↦ if h : Encases l r u x then (ih u h).choose else 0
      let M : ℕ := (hfin.toFinset.image f).sup id
      refine ⟨M + 1, Or.inr fun u hux ↦ ?_⟩
      have hmem : f u ∈ hfin.toFinset.image f :=
        Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hux)
      have hle : (ih u hux).choose ≤ M := by
        have := Finset.le_sup (f := id) hmem
        simpa [f, hux, M] using this
      exact peeledUpTo_mono l r hle (ih u hux).choose_spec
  let k := Nat.find (hpeel v)
  have hk : v ∈ peeledUpTo l r k := Nat.find_spec (hpeel v)
  cases hk0 : k with
  | zero =>
    rw [hk0] at hk
    exact False.elim hk
  | succ m =>
    refine ⟨m + 1, Nat.succ_pos m, ?_, ?_⟩
    · rwa [← hk0]
    · exact Nat.find_min (hpeel v) (by lia)

/-- The family of important subgraphs $\mathcal{G}$ of `G` under Unger's extended-abstract
definition (`main.tex:215-220`), parameterized by a level function `levels : ℕ → Set V`. -/
def importantSubgraphsExt [LT α] (G : SimpleGraph V) (l r : V → α)
    (levels : ℕ → Set V) : Set (Set V) :=
  {S |
    ((∃ k ≥ 5, Nonempty (G.induce S ≃g SimpleGraph.cycleGraph k)) ∧
      ∃ i ≥ 1, S ⊆ levels i ∪ levels (i + 1)) ∨
    ((Nonempty (G.induce S ≃g pawGraph) ∨ Nonempty (G.induce S ≃g diamondGraph) ∨
        Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4)) ∧
      ∀ u v : V, s(u, v) ∈ inducedCommonNeighborPairs G S →
        (∃ i ≥ 1, u ∈ levels i ∧ v ∈ levels i) ∨
        DirectlyEncases l r u v ∨ DirectlyEncases l r v u)}

/-- Membership characterization of `importantSubgraphsExt`. -/
theorem mem_importantSubgraphsExt_iff [LT α] {G : SimpleGraph V} {l r : V → α}
    {levels : ℕ → Set V} {S : Set V} :
    S ∈ importantSubgraphsExt G l r levels ↔
      ((∃ k ≥ 5, Nonempty (G.induce S ≃g SimpleGraph.cycleGraph k)) ∧
        ∃ i ≥ 1, S ⊆ levels i ∪ levels (i + 1)) ∨
      ((Nonempty (G.induce S ≃g pawGraph) ∨ Nonempty (G.induce S ≃g diamondGraph) ∨
          Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4)) ∧
        ∀ u v : V, s(u, v) ∈ inducedCommonNeighborPairs G S →
          (∃ i ≥ 1, u ∈ levels i ∧ v ∈ levels i) ∨
          DirectlyEncases l r u v ∨ DirectlyEncases l r v u) :=
  Iff.rfl

/-- The family of important subgraphs $\mathcal{G}_{\mathrm{thesis}}$ of `G` under Unger's PhD
thesis definition (`main.tex:352-361, 597-641`), parameterized by `levels : ℕ → Set V`.
For `cycleGraph 4` ($G_{\square}$), all chordless 4-cycles are included, which strengthens any
consistency witness (`main.tex:631-634`). -/
def importantSubgraphsThesis [LT α] (G : SimpleGraph V) (l r : V → α)
    (levels : ℕ → Set V) : Set (Set V) :=
  {S |
    ((∃ k ≥ 5, Nonempty (G.induce S ≃g SimpleGraph.cycleGraph k)) ∧
      ∃ i ≥ 1, S ⊆ levels i ∪ levels (i + 1)) ∨
    (Nonempty (G.induce S ≃g pawGraph) ∧
      ∃ i ≥ 1, ∀ u v : V, s(u, v) ∈ inducedCommonNeighborPairs G S →
        u ∈ levels i ∪ levels (i + 1) ∧ v ∈ levels i ∪ levels (i + 1)) ∨
    (Nonempty (G.induce S ≃g diamondGraph) ∧
      ∀ u v : V, s(u, v) ∈ inducedCommonNeighborPairs G S →
        DirectlyEncases l r u v ∨ DirectlyEncases l r v u ∨ r u < l v ∨ r v < l u) ∨
    Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4)}

/-- Membership characterization of `importantSubgraphsThesis`. -/
theorem mem_importantSubgraphsThesis_iff [LT α] {G : SimpleGraph V} {l r : V → α}
    {levels : ℕ → Set V} {S : Set V} :
    S ∈ importantSubgraphsThesis G l r levels ↔
      ((∃ k ≥ 5, Nonempty (G.induce S ≃g SimpleGraph.cycleGraph k)) ∧
        ∃ i ≥ 1, S ⊆ levels i ∪ levels (i + 1)) ∨
      (Nonempty (G.induce S ≃g pawGraph) ∧
        ∃ i ≥ 1, ∀ u v : V, s(u, v) ∈ inducedCommonNeighborPairs G S →
          u ∈ levels i ∪ levels (i + 1) ∧ v ∈ levels i ∪ levels (i + 1)) ∨
      (Nonempty (G.induce S ≃g diamondGraph) ∧
        ∀ u v : V, s(u, v) ∈ inducedCommonNeighborPairs G S →
          DirectlyEncases l r u v ∨ DirectlyEncases l r v u ∨ r u < l v ∨ r v < l u) ∨
      Nonempty (G.induce S ≃g SimpleGraph.cycleGraph 4) :=
  Iff.rfl

end ChordLevels

end Papers.arxiv_2309_02258
