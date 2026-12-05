module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02816.Defs
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup

/-!
# Binary decomposition trees and realized ASP multidigraphs

This module defines the binary decomposition tree `ASPTree` (`main.tex` lines 264–272) and its
genuine realized two-terminal multidigraph `ASPTree.toMultidigraph : Multidigraph t.Vertex t.Arc`,
together with exact `IsDipath` decompositions for leaves, parallel compositions, and series
compositions, plus disjoint-sum `recoveryDiff` algebra used by Algorithms 1 & 2 in `ASP.lean`.
-/

public section

namespace Papers.arxiv_2309_02816

open scoped List

/-! ### Binary decomposition trees and genuine realized ASP multidigraphs -/

/-- Vertex type of the parallel composition of two two-terminal multidigraphs: identifies
`s₁ = s₂` into `source` and `t₁ = t₂` into `sink`, keeping all internal vertices disjoint. -/
inductive ParallelVertex (V₁ V₂ : Type*) (s₁ t₁ : V₁) (s₂ t₂ : V₂) where
  /-- Identified common source vertex. -/
  | source
  /-- Identified common sink vertex. -/
  | sink
  /-- Internal vertex of the left subgraph. -/
  | left (v : V₁) (hs : v ≠ s₁) (ht : v ≠ t₁)
  /-- Internal vertex of the right subgraph. -/
  | right (v : V₂) (hs : v ≠ s₂) (ht : v ≠ t₂)
  deriving DecidableEq

/-- Vertex type of the series composition of two two-terminal multidigraphs: identifies `t₁ = s₂`
into `mid`, keeping all other vertices disjoint. -/
inductive SeriesVertex (V₁ V₂ : Type*) (t₁ : V₁) (s₂ : V₂) where
  /-- Identified interface vertex (`sink` of left = `source` of right). -/
  | mid
  /-- Non-sink vertex of the left subgraph. -/
  | left (v : V₁) (ht : v ≠ t₁)
  /-- Non-source vertex of the right subgraph. -/
  | right (v : V₂) (hs : v ≠ s₂)
  deriving DecidableEq

/-- Canonical embedding of `V₁` into `ParallelVertex V₁ V₂ s₁ t₁ s₂ t₂`. -/
def ParallelVertex.mapLeft {V₁ V₂ : Type*} [DecidableEq V₁] {s₁ t₁ : V₁} {s₂ t₂ : V₂}
    (v : V₁) : ParallelVertex V₁ V₂ s₁ t₁ s₂ t₂ :=
  if hs : v = s₁ then .source
  else if ht : v = t₁ then .sink
  else .left v hs ht

/-- Canonical embedding of `V₂` into `ParallelVertex V₁ V₂ s₁ t₁ s₂ t₂`. -/
def ParallelVertex.mapRight {V₁ V₂ : Type*} [DecidableEq V₂] {s₁ t₁ : V₁} {s₂ t₂ : V₂}
    (v : V₂) : ParallelVertex V₁ V₂ s₁ t₁ s₂ t₂ :=
  if hs : v = s₂ then .source
  else if ht : v = t₂ then .sink
  else .right v hs ht

/-- Canonical embedding of `V₁` into `SeriesVertex V₁ V₂ t₁ s₂`. -/
def SeriesVertex.mapLeft {V₁ V₂ : Type*} [DecidableEq V₁] {t₁ : V₁} {s₂ : V₂}
    (v : V₁) : SeriesVertex V₁ V₂ t₁ s₂ :=
  if ht : v = t₁ then .mid else .left v ht

/-- Canonical embedding of `V₂` into `SeriesVertex V₁ V₂ t₁ s₂`. -/
def SeriesVertex.mapRight {V₁ V₂ : Type*} [DecidableEq V₂] {t₁ : V₁} {s₂ : V₂}
    (v : V₂) : SeriesVertex V₁ V₂ t₁ s₂ :=
  if hs : v = s₂ then .mid else .right v hs

theorem ParallelVertex.mapLeft_injective {V₁ V₂ : Type*} [DecidableEq V₁] {s₁ t₁ : V₁}
    {s₂ t₂ : V₂} :
    Function.Injective (ParallelVertex.mapLeft (V₂ := V₂) (s₁ := s₁) (t₁ := t₁)
      (s₂ := s₂) (t₂ := t₂)) := by
  intro u v hEq
  unfold ParallelVertex.mapLeft at hEq
  split_ifs at hEq <;> first | (subst_vars; rfl) | (cases hEq; rfl)

theorem ParallelVertex.mapRight_injective {V₁ V₂ : Type*} [DecidableEq V₂] {s₁ t₁ : V₁}
    {s₂ t₂ : V₂} :
    Function.Injective (ParallelVertex.mapRight (V₁ := V₁) (s₁ := s₁) (t₁ := t₁)
      (s₂ := s₂) (t₂ := t₂)) := by
  intro u v hEq
  unfold ParallelVertex.mapRight at hEq
  split_ifs at hEq <;> first | (subst_vars; rfl) | (cases hEq; rfl)

theorem SeriesVertex.mapLeft_injective {V₁ V₂ : Type*} [DecidableEq V₁] {t₁ : V₁} {s₂ : V₂} :
    Function.Injective (SeriesVertex.mapLeft (V₂ := V₂) (t₁ := t₁) (s₂ := s₂)) := by
  intro u v hEq
  unfold SeriesVertex.mapLeft at hEq
  split_ifs at hEq <;> first | (subst_vars; rfl) | (cases hEq; rfl)

theorem SeriesVertex.mapRight_injective {V₁ V₂ : Type*} [DecidableEq V₂] {t₁ : V₁} {s₂ : V₂} :
    Function.Injective (SeriesVertex.mapRight (V₁ := V₁) (t₁ := t₁) (s₂ := s₂)) := by
  intro u v hEq
  unfold SeriesVertex.mapRight at hEq
  split_ifs at hEq <;> first | (subst_vars; rfl) | (cases hEq; rfl)

private theorem ParallelVertex.mapRight_ne_left {V₁ V₂ : Type*} [DecidableEq V₂] {s₁ t₁ : V₁}
    {s₂ t₂ : V₂} (v : V₂) (u : V₁) (hs : u ≠ s₁) (ht : u ≠ t₁) :
    (ParallelVertex.mapRight (V₁ := V₁) (s₁ := s₁) (t₁ := t₁) (s₂ := s₂) (t₂ := t₂) v) ≠
      ParallelVertex.left u hs ht := by
  unfold ParallelVertex.mapRight
  split_ifs <;> intro h <;> cases h

private theorem ParallelVertex.mapLeft_ne_right {V₁ V₂ : Type*} [DecidableEq V₁] {s₁ t₁ : V₁}
    {s₂ t₂ : V₂} (v : V₁) (u : V₂) (hs : u ≠ s₂) (ht : u ≠ t₂) :
    (ParallelVertex.mapLeft (V₂ := V₂) (s₁ := s₁) (t₁ := t₁) (s₂ := s₂) (t₂ := t₂) v) ≠
      ParallelVertex.right u hs ht := by
  unfold ParallelVertex.mapLeft
  split_ifs <;> intro h <;> cases h

private theorem SeriesVertex.mapLeft_ne_right {V₁ V₂ : Type*} [DecidableEq V₁] {t₁ : V₁} {s₂ : V₂}
    (v : V₁) (u : V₂) (hs : u ≠ s₂) :
    (SeriesVertex.mapLeft (V₂ := V₂) (t₁ := t₁) (s₂ := s₂) v) ≠ SeriesVertex.right u hs := by
  unfold SeriesVertex.mapLeft
  split_ifs <;> intro h <;> cases h

private theorem SeriesVertex.mapRight_ne_left {V₁ V₂ : Type*} [DecidableEq V₂] {t₁ : V₁} {s₂ : V₂}
    (v : V₂) (u : V₁) (ht : u ≠ t₁) :
    (SeriesVertex.mapRight (V₁ := V₁) (t₁ := t₁) (s₂ := s₂) v) ≠ SeriesVertex.left u ht := by
  unfold SeriesVertex.mapRight
  split_ifs <;> intro h <;> cases h

/-- Binary decomposition tree `𝒯` of a two-terminal arc series-parallel (ASP) multidigraph
(`main.tex`, lines 264–272). Each leaf represents a single arc; internal nodes represent parallel
(`P`) and series (`S`) composition. -/
inductive ASPTree : Type where
  /-- A single-arc ASP multidigraph. -/
  | leaf
  /-- Parallel composition `P(left, right)`. -/
  | parallel (left right : ASPTree)
  /-- Series composition `S(left, right)`. -/
  | series (left right : ASPTree)
  deriving DecidableEq

namespace ASPTree

/-- Number of arcs `|A|` (leaves) in the ASP multidigraph represented by `t`. -/
def numArcs : ASPTree → ℕ
  | leaf => 1
  | parallel l r => l.numArcs + r.numArcs
  | series l r => l.numArcs + r.numArcs

@[simp]
theorem numArcs_leaf : leaf.numArcs = 1 := by rfl

@[simp]
theorem numArcs_parallel (l r : ASPTree) : (parallel l r).numArcs = l.numArcs + r.numArcs := by rfl

@[simp]
theorem numArcs_series (l r : ASPTree) : (series l r).numArcs = l.numArcs + r.numArcs := by rfl

theorem one_le_numArcs : ∀ t : ASPTree, 1 ≤ t.numArcs
  | leaf => le_rfl
  | parallel l r => by simp only [numArcs]; have := l.one_le_numArcs; omega
  | series l r => by simp only [numArcs]; have := l.one_le_numArcs; omega

/-- The arc type of the ASP multidigraph realized by `t`. -/
abbrev Arc : ASPTree → Type
  | leaf => Unit
  | parallel l r => l.Arc ⊕ r.Arc
  | series l r => l.Arc ⊕ r.Arc

instance instDecidableEqArc : ∀ t : ASPTree, DecidableEq t.Arc
  | leaf => inferInstanceAs (DecidableEq Unit)
  | parallel l r =>
    let _ : DecidableEq l.Arc := instDecidableEqArc l
    let _ : DecidableEq r.Arc := instDecidableEqArc r
    inferInstanceAs (DecidableEq (l.Arc ⊕ r.Arc))
  | series l r =>
    let _ : DecidableEq l.Arc := instDecidableEqArc l
    let _ : DecidableEq r.Arc := instDecidableEqArc r
    inferInstanceAs (DecidableEq (l.Arc ⊕ r.Arc))

instance instFintypeArc : ∀ t : ASPTree, Fintype t.Arc
  | leaf => inferInstanceAs (Fintype Unit)
  | parallel l r =>
    let _ : Fintype l.Arc := instFintypeArc l
    let _ : Fintype r.Arc := instFintypeArc r
    inferInstanceAs (Fintype (l.Arc ⊕ r.Arc))
  | series l r =>
    let _ : Fintype l.Arc := instFintypeArc l
    let _ : Fintype r.Arc := instFintypeArc r
    inferInstanceAs (Fintype (l.Arc ⊕ r.Arc))

/-- Exact cardinality of `t.Arc` equals `t.numArcs` (`|A|`). -/
theorem card_arc : ∀ t : ASPTree, Fintype.card t.Arc = t.numArcs
  | leaf => by decide
  | parallel l r => by
    let _ : Fintype l.Arc := instFintypeArc l
    let _ : Fintype r.Arc := instFintypeArc r
    change Fintype.card (l.Arc ⊕ r.Arc) = l.numArcs + r.numArcs
    rw [Fintype.card_sum, l.card_arc, r.card_arc]
  | series l r => by
    let _ : Fintype l.Arc := instFintypeArc l
    let _ : Fintype r.Arc := instFintypeArc r
    change Fintype.card (l.Arc ⊕ r.Arc) = l.numArcs + r.numArcs
    rw [Fintype.card_sum, l.card_arc, r.card_arc]

/-- Mutually defined vertex carrier, terminals, and `DecidableEq` instance of `t.toMultidigraph`. -/
structure Realization (A : Type) where
  /-- Vertex type of the realized multidigraph. -/
  Vertex : Type
  /-- Decidable vertex equality. -/
  decEq : DecidableEq Vertex
  /-- Distinguished source vertex. -/
  source : Vertex
  /-- Distinguished sink vertex. -/
  sink : Vertex
  /-- The source and sink are distinct. -/
  source_ne_sink : source ≠ sink
  /-- Underlying multidigraph on `(Vertex, A)`. -/
  graph : Multidigraph Vertex A
  /-- No arc enters `source`. -/
  isSource : graph.IsSource source
  /-- No arc leaves `sink`. -/
  isSink : graph.IsSink sink

/-- Realize a binary decomposition tree `t : ASPTree` as a genuine two-terminal multidigraph. -/
def realize : (t : ASPTree) → Realization t.Arc
  | leaf =>
    { Vertex := Bool
      decEq := inferInstance
      source := false
      sink := true
      source_ne_sink := Bool.false_ne_true
      graph := ⟨fun _ => false, fun _ => true⟩
      isSource := (Multidigraph.isSource_iff _ _).mpr fun _ => Bool.false_ne_true.symm
      isSink := (Multidigraph.isSink_iff _ _).mpr fun _ => Bool.false_ne_true }
  | parallel l r =>
    let R₁ := realize l
    let R₂ := realize r
    let _ : DecidableEq R₁.Vertex := R₁.decEq
    let _ : DecidableEq R₂.Vertex := R₂.decEq
    { Vertex := ParallelVertex R₁.Vertex R₂.Vertex R₁.source R₁.sink R₂.source R₂.sink
      decEq := inferInstance
      source := .source
      sink := .sink
      source_ne_sink := by intro h; cases h
      graph :=
        { src := fun e => match e with
            | Sum.inl e₁ => ParallelVertex.mapLeft (R₁.graph.src e₁)
            | Sum.inr e₂ => ParallelVertex.mapRight (R₂.graph.src e₂)
          tgt := fun e => match e with
            | Sum.inl e₁ => ParallelVertex.mapLeft (R₁.graph.tgt e₁)
            | Sum.inr e₂ => ParallelVertex.mapRight (R₂.graph.tgt e₂) }
      isSource := (Multidigraph.isSource_iff _ _).mpr fun e => by
        cases e with
        | inl e₁ =>
          have h := (Multidigraph.isSource_iff _ _).mp R₁.isSource e₁
          simp only [ParallelVertex.mapLeft, h, ↓reduceDIte]
          split_ifs <;> intro hc <;> cases hc
        | inr e₂ =>
          have h := (Multidigraph.isSource_iff _ _).mp R₂.isSource e₂
          simp only [ParallelVertex.mapRight, h, ↓reduceDIte]
          split_ifs <;> intro hc <;> cases hc
      isSink := (Multidigraph.isSink_iff _ _).mpr fun e => by
        cases e with
        | inl e₁ =>
          have h := (Multidigraph.isSink_iff _ _).mp R₁.isSink e₁
          simp only [ParallelVertex.mapLeft, h, ↓reduceDIte]
          split_ifs <;> intro hc <;> cases hc
        | inr e₂ =>
          have h := (Multidigraph.isSink_iff _ _).mp R₂.isSink e₂
          simp only [ParallelVertex.mapRight, h, ↓reduceDIte]
          split_ifs <;> intro hc <;> cases hc }
  | series l r =>
    let R₁ := realize l
    let R₂ := realize r
    let _ : DecidableEq R₁.Vertex := R₁.decEq
    let _ : DecidableEq R₂.Vertex := R₂.decEq
    { Vertex := SeriesVertex R₁.Vertex R₂.Vertex R₁.sink R₂.source
      decEq := inferInstance
      source := .left R₁.source R₁.source_ne_sink
      sink := .right R₂.sink R₂.source_ne_sink.symm
      source_ne_sink := by intro h; cases h
      graph :=
        { src := fun e => match e with
            | Sum.inl e₁ => SeriesVertex.mapLeft (R₁.graph.src e₁)
            | Sum.inr e₂ => SeriesVertex.mapRight (R₂.graph.src e₂)
          tgt := fun e => match e with
            | Sum.inl e₁ => SeriesVertex.mapLeft (R₁.graph.tgt e₁)
            | Sum.inr e₂ => SeriesVertex.mapRight (R₂.graph.tgt e₂) }
      isSource := (Multidigraph.isSource_iff _ _).mpr fun e => by
        cases e with
        | inl e₁ =>
          have h := (Multidigraph.isSource_iff _ _).mp R₁.isSource e₁
          simp only [SeriesVertex.mapLeft]
          split_ifs with h1
          · intro hc; cases hc
          · intro hc; exact h (SeriesVertex.left.inj hc)
        | inr e₂ =>
          simp only [SeriesVertex.mapRight]
          split_ifs <;> intro hc <;> cases hc
      isSink := (Multidigraph.isSink_iff _ _).mpr fun e => by
        cases e with
        | inl e₁ =>
          simp only [SeriesVertex.mapLeft]
          split_ifs <;> intro hc <;> cases hc
        | inr e₂ =>
          have h := (Multidigraph.isSink_iff _ _).mp R₂.isSink e₂
          simp only [SeriesVertex.mapRight]
          split_ifs with h1
          · intro hc; cases hc
          · intro hc; exact h (SeriesVertex.right.inj hc) }

/-- Vertex type of the ASP multidigraph realized by `t`. -/
abbrev Vertex (t : ASPTree) : Type := (realize t).Vertex

instance instDecidableEqVertex (t : ASPTree) : DecidableEq t.Vertex := (realize t).decEq

/-- Source vertex of the ASP multidigraph realized by `t`. -/
abbrev source (t : ASPTree) : t.Vertex := (realize t).source

/-- Sink vertex of the ASP multidigraph realized by `t`. -/
abbrev sink (t : ASPTree) : t.Vertex := (realize t).sink

/-- The genuine `Multidigraph t.Vertex t.Arc` realized by the binary decomposition tree `t`. -/
abbrev toMultidigraph (t : ASPTree) : Multidigraph t.Vertex t.Arc := (realize t).graph

theorem source_ne_sink (t : ASPTree) : t.source ≠ t.sink := (realize t).source_ne_sink

theorem isSource_source (t : ASPTree) : t.toMultidigraph.IsSource t.source := (realize t).isSource

theorem isSink_sink (t : ASPTree) : t.toMultidigraph.IsSink t.sink := (realize t).isSink

/-! ### Exact `IsDipath` characterization for `leaf`, `parallel`, and `series` -/

/-- The unique `source`–`sink` simple path in a leaf ASP multidigraph is `[()]`. -/
theorem isDipath_leaf_iff (p : List leaf.Arc) :
    leaf.toMultidigraph.IsDipath leaf.source leaf.sink p ↔ p = [()] := by
  constructor
  · intro hp
    cases p with
    | nil => exact absurd (hp.2.2.2.1 rfl) leaf.source_ne_sink
    | cons e rest =>
      cases e
      cases rest with
      | nil => rfl
      | cons e₂ _ =>
        have hch := (List.isChain_cons_cons.mp hp.1).1
        simp [toMultidigraph, realize] at hch
  · rintro rfl
    exact (leaf.toMultidigraph.isDipath_singleton_iff).mpr ⟨rfl, rfl, leaf.source_ne_sink⟩

/-- Every `source`–`sink` simple path in an ASP multidigraph is nonempty (`1 ≤ p.length`). -/
theorem ne_nil_of_isDipath {t : ASPTree} {p : List t.Arc}
    (hp : t.toMultidigraph.IsDipath t.source t.sink p) : p ≠ [] :=
  fun hnil => t.source_ne_sink (hp.2.2.2.1 hnil)

/-- Exact characterization of `source`–`sink` simple paths in a parallel composition
`parallel l r`: disjoint union `Φ_{left} ⊔ Φ_{right}` (`main.tex`, lines 392–393). -/
theorem isDipath_parallel_iff (l r : ASPTree) (p : List (parallel l r).Arc) :
    (parallel l r).toMultidigraph.IsDipath (parallel l r).source (parallel l r).sink p ↔
      (∃ p₁ : List l.Arc, l.toMultidigraph.IsDipath l.source l.sink p₁ ∧ p = p₁.map Sum.inl) ∨
      (∃ p₂ : List r.Arc, r.toMultidigraph.IsDipath r.source r.sink p₂ ∧ p = p₂.map Sum.inr) := by
  let _ : DecidableEq l.Vertex := l.instDecidableEqVertex
  let _ : DecidableEq r.Vertex := r.instDecidableEqVertex
  let fL : l.Vertex → (parallel l r).Vertex :=
    ParallelVertex.mapLeft (V₂ := r.Vertex) (s₁ := l.source) (t₁ := l.sink)
      (s₂ := r.source) (t₂ := r.sink)
  let fR : r.Vertex → (parallel l r).Vertex :=
    ParallelVertex.mapRight (V₁ := l.Vertex) (s₁ := l.source) (t₁ := l.sink)
      (s₂ := r.source) (t₂ := r.sink)
  have hml_inj : Function.Injective fL := ParallelVertex.mapLeft_injective
  have hmr_inj : Function.Injective fR := ParallelVertex.mapRight_injective
  have hml_s : fL l.source = (parallel l r).source := by
    change ParallelVertex.mapLeft l.source = ParallelVertex.source
    simp [ParallelVertex.mapLeft]
  have hml_t : fL l.sink = (parallel l r).sink := by
    change ParallelVertex.mapLeft l.sink = ParallelVertex.sink
    simp [ParallelVertex.mapLeft, l.source_ne_sink.symm]
  have hmr_s : fR r.source = (parallel l r).source := by
    change ParallelVertex.mapRight r.source = ParallelVertex.source
    simp [ParallelVertex.mapRight]
  have hmr_t : fR r.sink = (parallel l r).sink := by
    change ParallelVertex.mapRight r.sink = ParallelVertex.sink
    simp [ParallelVertex.mapRight, r.source_ne_sink.symm]
  have hsrc_inl : ∀ a : l.Arc, (parallel l r).toMultidigraph.src (Sum.inl a) =
      fL (l.toMultidigraph.src a) := fun _ => rfl
  have htgt_inl : ∀ a : l.Arc, (parallel l r).toMultidigraph.tgt (Sum.inl a) =
      fL (l.toMultidigraph.tgt a) := fun _ => rfl
  have hsrc_inr : ∀ a : r.Arc, (parallel l r).toMultidigraph.src (Sum.inr a) =
      fR (r.toMultidigraph.src a) := fun _ => rfl
  have htgt_inr : ∀ a : r.Arc, (parallel l r).toMultidigraph.tgt (Sum.inr a) =
      fR (r.toMultidigraph.tgt a) := fun _ => rfl
  constructor
  · intro hp
    cases p with
    | nil => exact absurd (hp.2.2.2.1 rfl) (parallel l r).source_ne_sink
    | cons e rest =>
      cases e with
      | inl e₁ =>
        have hall_inl : ∀ {u : l.Vertex} {q : List (parallel l r).Arc},
            u ≠ l.source →
            (parallel l r).toMultidigraph.IsDipath (fL u) (parallel l r).sink q →
            ∃ q₁ : List l.Arc, q = q₁.map Sum.inl := by
          intro u q
          induction q generalizing u with
          | nil => intro _ _; exact ⟨[], rfl⟩
          | cons a qs ih =>
            intro hu hq
            have hsrc_a : (parallel l r).toMultidigraph.src a = fL u := hq.2.2.1 a rfl
            have hu_nt : u ≠ l.sink := by
              intro hut
              have hsink : (parallel l r).toMultidigraph.src a = (parallel l r).sink := by
                rw [hsrc_a, hut]; exact hml_t
              exact (Multidigraph.isSink_iff _ _).mp (parallel l r).isSink_sink a hsink
            cases a with
            | inl a₁ =>
              obtain ⟨q₁, rfl⟩ := ih ((Multidigraph.isSource_iff _ _).mp l.isSource_source a₁)
                hq.tail
              exact ⟨a₁ :: q₁, rfl⟩
            | inr a₂ =>
              exfalso
              have hleft : ParallelVertex.mapLeft (V₂ := r.Vertex) (s₁ := l.source) (t₁ := l.sink)
                  (s₂ := r.source) (t₂ := r.sink) u = ParallelVertex.left u hu hu_nt := by
                simp [ParallelVertex.mapLeft, hu, hu_nt]
              exact ParallelVertex.mapRight_ne_left (r.toMultidigraph.src a₂) u hu hu_nt
                (hsrc_a.trans hleft)
        obtain ⟨p₁', hp₁'Eq⟩ :=
          hall_inl ((Multidigraph.isSource_iff _ _).mp l.isSource_source e₁) hp.tail
        set p₁ : List l.Arc := e₁ :: p₁'
        have hpEq : Sum.inl e₁ :: rest = p₁.map Sum.inl := by simp [p₁, hp₁'Eq]
        left
        refine ⟨p₁, ?_, hpEq⟩
        rw [hpEq] at hp
        have hch : p₁.IsChain (fun a b => l.toMultidigraph.tgt a = l.toMultidigraph.src b) := by
          have h1 := hp.1
          rw [List.isChain_map] at h1
          exact h1.imp fun {a b} hab => hml_inj (by simpa [htgt_inl, hsrc_inl] using hab)
        have hnd : (l.source :: p₁.map l.toMultidigraph.tgt).Nodup := by
          have h1 := hp.2.1
          have hmap :
              (parallel l r).source :: (p₁.map Sum.inl).map (parallel l r).toMultidigraph.tgt =
                (l.source :: p₁.map l.toMultidigraph.tgt).map fL := by
            simp only [List.map_cons, List.map_map, hml_s]; rfl
          rw [hmap] at h1
          exact h1.of_map _
        have hhd : ∀ a ∈ p₁.head?, l.toMultidigraph.src a = l.source := by
          intro a ha
          have h1 := hp.2.2.1 (Sum.inl a) (by simp [List.head?_map, Option.mem_def.mp ha])
          exact hml_inj (h1.trans hml_s.symm)
        have hnil : p₁ = [] → l.source = l.sink := by
          intro h; simp [p₁] at h
        have hlt : ∀ a ∈ p₁.getLast?, l.toMultidigraph.tgt a = l.sink := by
          intro a ha
          have h1 := hp.2.2.2.2 (Sum.inl a) (by simp [List.getLast?_map, Option.mem_def.mp ha])
          exact hml_inj (h1.trans hml_t.symm)
        exact ⟨hch, hnd, hhd, hnil, hlt⟩
      | inr e₂ =>
        have hall_inr : ∀ {u : r.Vertex} {q : List (parallel l r).Arc},
            u ≠ r.source →
            (parallel l r).toMultidigraph.IsDipath (fR u) (parallel l r).sink q →
            ∃ q₂ : List r.Arc, q = q₂.map Sum.inr := by
          intro u q
          induction q generalizing u with
          | nil => intro _ _; exact ⟨[], rfl⟩
          | cons a qs ih =>
            intro hu hq
            have hsrc_a : (parallel l r).toMultidigraph.src a = fR u := hq.2.2.1 a rfl
            have hu_nt : u ≠ r.sink := by
              intro hut
              have hsink : (parallel l r).toMultidigraph.src a = (parallel l r).sink := by
                rw [hsrc_a, hut]; exact hmr_t
              exact (Multidigraph.isSink_iff _ _).mp (parallel l r).isSink_sink a hsink
            cases a with
            | inr a₂ =>
              obtain ⟨q₂, rfl⟩ := ih ((Multidigraph.isSource_iff _ _).mp r.isSource_source a₂)
                hq.tail
              exact ⟨a₂ :: q₂, rfl⟩
            | inl a₁ =>
              exfalso
              have hright : ParallelVertex.mapRight (V₁ := l.Vertex) (s₁ := l.source) (t₁ := l.sink)
                  (s₂ := r.source) (t₂ := r.sink) u = ParallelVertex.right u hu hu_nt := by
                simp [ParallelVertex.mapRight, hu, hu_nt]
              exact ParallelVertex.mapLeft_ne_right (l.toMultidigraph.src a₁) u hu hu_nt
                (hsrc_a.trans hright)
        obtain ⟨p₂', hp₂'Eq⟩ :=
          hall_inr ((Multidigraph.isSource_iff _ _).mp r.isSource_source e₂) hp.tail
        set p₂ : List r.Arc := e₂ :: p₂'
        have hpEq : Sum.inr e₂ :: rest = p₂.map Sum.inr := by simp [p₂, hp₂'Eq]
        right
        refine ⟨p₂, ?_, hpEq⟩
        rw [hpEq] at hp
        have hch : p₂.IsChain (fun a b => r.toMultidigraph.tgt a = r.toMultidigraph.src b) := by
          have h1 := hp.1
          rw [List.isChain_map] at h1
          exact h1.imp fun {a b} hab => hmr_inj (by simpa [htgt_inr, hsrc_inr] using hab)
        have hnd : (r.source :: p₂.map r.toMultidigraph.tgt).Nodup := by
          have h1 := hp.2.1
          have hmap :
              (parallel l r).source :: (p₂.map Sum.inr).map (parallel l r).toMultidigraph.tgt =
                (r.source :: p₂.map r.toMultidigraph.tgt).map fR := by
            simp only [List.map_cons, List.map_map, hmr_s]; rfl
          rw [hmap] at h1
          exact h1.of_map _
        have hhd : ∀ a ∈ p₂.head?, r.toMultidigraph.src a = r.source := by
          intro a ha
          have h1 := hp.2.2.1 (Sum.inr a) (by simp [List.head?_map, Option.mem_def.mp ha])
          exact hmr_inj (h1.trans hmr_s.symm)
        have hnil : p₂ = [] → r.source = r.sink := by
          intro h; simp [p₂] at h
        have hlt : ∀ a ∈ p₂.getLast?, r.toMultidigraph.tgt a = r.sink := by
          intro a ha
          have h1 := hp.2.2.2.2 (Sum.inr a) (by simp [List.getLast?_map, Option.mem_def.mp ha])
          exact hmr_inj (h1.trans hmr_t.symm)
        exact ⟨hch, hnd, hhd, hnil, hlt⟩
  · rintro (⟨p₁, hp₁, rfl⟩ | ⟨p₂, hp₂, rfl⟩)
    · have hch : (p₁.map Sum.inl).IsChain
          (fun a b => (parallel l r).toMultidigraph.tgt a =
            (parallel l r).toMultidigraph.src b) := by
        rw [List.isChain_map]
        exact hp₁.1.imp fun {a b} hab => congrArg fL hab
      have hnd : ((parallel l r).source ::
          (p₁.map Sum.inl).map (parallel l r).toMultidigraph.tgt).Nodup := by
        have hmap : (parallel l r).source :: (p₁.map Sum.inl).map (parallel l r).toMultidigraph.tgt
            = (l.source :: p₁.map l.toMultidigraph.tgt).map fL := by
          rw [List.map_cons, hml_s, List.map_map, List.map_map]
          congr 1
        rw [hmap]
        exact hp₁.2.1.map hml_inj
      refine ⟨hch, hnd, ?_, ?_, ?_⟩
      · intro a ha
        rw [List.head?_map] at ha
        cases hh : p₁.head? with
        | none => simp [hh] at ha
        | some a₁ =>
          simp only [hh, Option.map_some, Option.mem_def, Option.some.injEq] at ha
          subst ha
          rw [hsrc_inl, hp₁.2.2.1 a₁ hh, hml_s]
      · intro hnil
        exact absurd (List.map_eq_nil_iff.mp hnil) (ne_nil_of_isDipath hp₁)
      · intro a ha
        rw [List.getLast?_map] at ha
        cases hl' : p₁.getLast? with
        | none => simp [hl'] at ha
        | some a₁ =>
          simp only [hl', Option.map_some, Option.mem_def, Option.some.injEq] at ha
          subst ha
          rw [htgt_inl, hp₁.2.2.2.2 a₁ hl', hml_t]
    · have hch : (p₂.map Sum.inr).IsChain
          (fun a b => (parallel l r).toMultidigraph.tgt a =
            (parallel l r).toMultidigraph.src b) := by
        rw [List.isChain_map]
        exact hp₂.1.imp fun {a b} hab => congrArg fR hab
      have hnd : ((parallel l r).source ::
          (p₂.map Sum.inr).map (parallel l r).toMultidigraph.tgt).Nodup := by
        have hmap : (parallel l r).source :: (p₂.map Sum.inr).map (parallel l r).toMultidigraph.tgt
            = (r.source :: p₂.map r.toMultidigraph.tgt).map fR := by
          rw [List.map_cons, hmr_s, List.map_map, List.map_map]
          congr 1
        rw [hmap]
        exact hp₂.2.1.map hmr_inj
      refine ⟨hch, hnd, ?_, ?_, ?_⟩
      · intro a ha
        rw [List.head?_map] at ha
        cases hh : p₂.head? with
        | none => simp [hh] at ha
        | some a₂ =>
          simp only [hh, Option.map_some, Option.mem_def, Option.some.injEq] at ha
          subst ha
          rw [hsrc_inr, hp₂.2.2.1 a₂ hh, hmr_s]
      · intro hnil
        exact absurd (List.map_eq_nil_iff.mp hnil) (ne_nil_of_isDipath hp₂)
      · intro a ha
        rw [List.getLast?_map] at ha
        cases hl' : p₂.getLast? with
        | none => simp [hl'] at ha
        | some a₂ =>
          simp only [hl', Option.map_some, Option.mem_def, Option.some.injEq] at ha
          subst ha
          rw [htgt_inr, hp₂.2.2.2.2 a₂ hl', hmr_t]

/-- Exact characterization of `source`–`sink` simple paths in a series composition
`series l r`: unique concatenation `p₁ ++ p₂` through the identified interface vertex `mid`
(`main.tex`, lines 404–409). -/
theorem isDipath_series_iff (l r : ASPTree) (p : List (series l r).Arc) :
    (series l r).toMultidigraph.IsDipath (series l r).source (series l r).sink p ↔
      ∃ (p₁ : List l.Arc) (p₂ : List r.Arc),
        l.toMultidigraph.IsDipath l.source l.sink p₁ ∧
        r.toMultidigraph.IsDipath r.source r.sink p₂ ∧
        p = p₁.map Sum.inl ++ p₂.map Sum.inr := by
  let _ : DecidableEq l.Vertex := l.instDecidableEqVertex
  let _ : DecidableEq r.Vertex := r.instDecidableEqVertex
  let fL : l.Vertex → (series l r).Vertex :=
    SeriesVertex.mapLeft (V₂ := r.Vertex) (t₁ := l.sink) (s₂ := r.source)
  let fR : r.Vertex → (series l r).Vertex :=
    SeriesVertex.mapRight (V₁ := l.Vertex) (t₁ := l.sink) (s₂ := r.source)
  have hml_inj : Function.Injective fL := SeriesVertex.mapLeft_injective
  have hmr_inj : Function.Injective fR := SeriesVertex.mapRight_injective
  have hml_t : fL l.sink = fR r.source := by
    change SeriesVertex.mapLeft l.sink = SeriesVertex.mapRight r.source
    simp [SeriesVertex.mapLeft, SeriesVertex.mapRight]
  have hml_s : fL l.source = (series l r).source := by
    change SeriesVertex.mapLeft l.source = SeriesVertex.left l.source l.source_ne_sink
    simp [SeriesVertex.mapLeft, l.source_ne_sink]
  have hmr_t : fR r.sink = (series l r).sink := by
    change SeriesVertex.mapRight r.sink = SeriesVertex.right r.sink r.source_ne_sink.symm
    simp [SeriesVertex.mapRight, r.source_ne_sink.symm]
  have hsrc_inl : ∀ a : l.Arc, (series l r).toMultidigraph.src (Sum.inl a) =
      fL (l.toMultidigraph.src a) := fun _ => rfl
  have htgt_inl : ∀ a : l.Arc, (series l r).toMultidigraph.tgt (Sum.inl a) =
      fL (l.toMultidigraph.tgt a) := fun _ => rfl
  have hsrc_inr : ∀ a : r.Arc, (series l r).toMultidigraph.src (Sum.inr a) =
      fR (r.toMultidigraph.src a) := fun _ => rfl
  have htgt_inr : ∀ a : r.Arc, (series l r).toMultidigraph.tgt (Sum.inr a) =
      fR (r.toMultidigraph.tgt a) := fun _ => rfl
  have hfL_ne_fR_of_ne_sink : ∀ (u : l.Vertex) (v : r.Vertex), u ≠ l.sink → fL u ≠ fR v := by
    intro u v hu hEq
    have h1 : SeriesVertex.mapLeft (V₂ := r.Vertex) (t₁ := l.sink) (s₂ := r.source) u =
        SeriesVertex.left u hu := by simp [SeriesVertex.mapLeft, hu]
    exact SeriesVertex.mapRight_ne_left v u hu (hEq.symm.trans h1)
  have hfL_ne_fR_of_ne_src : ∀ (u : l.Vertex) (v : r.Vertex), v ≠ r.source → fL u ≠ fR v := by
    intro u v hv hEq
    have h1 : SeriesVertex.mapRight (V₁ := l.Vertex) (t₁ := l.sink) (s₂ := r.source) v =
        SeriesVertex.right v hv := by simp [SeriesVertex.mapRight, hv]
    exact SeriesVertex.mapLeft_ne_right u v hv (hEq.trans h1)
  constructor
  · intro hp
    -- Helper 1: any dipath from `fR u` to `sink` uses only `Sum.inr` arcs.
    have hright_only : ∀ {u : r.Vertex} {q : List (series l r).Arc},
        (series l r).toMultidigraph.IsDipath (fR u) (series l r).sink q →
        ∃ q₂ : List r.Arc, r.toMultidigraph.IsDipath u r.sink q₂ ∧ q = q₂.map Sum.inr := by
      intro u q
      induction q generalizing u with
      | nil =>
        intro hq
        have hu_eq : u = r.sink := hmr_inj ((hq.2.2.2.1 rfl).trans hmr_t.symm)
        exact ⟨[], (r.toMultidigraph.isDipath_nil_iff).mpr hu_eq, rfl⟩
      | cons a qs ih =>
        intro hq
        have hsrc_a : (series l r).toMultidigraph.src a = fR u := hq.2.2.1 a rfl
        cases a with
        | inl a₁ =>
          exfalso
          have hns : l.toMultidigraph.src a₁ ≠ l.sink :=
            (Multidigraph.isSink_iff _ _).mp l.isSink_sink a₁
          exact hfL_ne_fR_of_ne_sink (l.toMultidigraph.src a₁) u hns hsrc_a
        | inr a₂ =>
          have hsrc₂ : r.toMultidigraph.src a₂ = u := hmr_inj hsrc_a
          obtain ⟨q₂, hq₂, hqEq⟩ := ih hq.tail
          have hnd : (u :: (a₂ :: q₂).map r.toMultidigraph.tgt).Nodup := by
            have h1 := hq.2.1
            rw [hqEq] at h1
            have hmap : fR u :: (Sum.inr a₂ :: q₂.map Sum.inr).map (series l r).toMultidigraph.tgt =
                (u :: (a₂ :: q₂).map r.toMultidigraph.tgt).map fR := by
              simp only [List.map_cons, List.map_map]
              rfl
            rw [hmap] at h1
            exact h1.of_map _
          have hw : r.toMultidigraph.IsArcWalk u r.sink (a₂ :: q₂) :=
            hq₂.isArcWalk.cons hsrc₂ rfl
          exact ⟨a₂ :: q₂, (r.toMultidigraph.isDipath_iff_isArcWalk_and_nodup).mpr ⟨hw, hnd⟩,
            by simp [hqEq]⟩
    -- Helper 2: any dipath from `fL u` to `sink` splits at `mid`.
    have hsplit_left : ∀ {u : l.Vertex} {q : List (series l r).Arc},
        (series l r).toMultidigraph.IsDipath (fL u) (series l r).sink q →
        ∃ (q₁ : List l.Arc) (q₂ : List r.Arc),
          l.toMultidigraph.IsDipath u l.sink q₁ ∧
          r.toMultidigraph.IsDipath r.source r.sink q₂ ∧
          q = q₁.map Sum.inl ++ q₂.map Sum.inr := by
      intro u q
      induction q generalizing u with
      | nil =>
        intro hq
        have heq : fL u = fR r.sink := (hq.2.2.2.1 rfl).trans hmr_t.symm
        exact absurd heq (hfL_ne_fR_of_ne_src u r.sink r.source_ne_sink.symm)
      | cons a qs ih =>
        intro hq
        by_cases hut : u = l.sink
        · subst hut
          rw [hml_t] at hq
          obtain ⟨q₂, hq₂, hqEq⟩ := hright_only hq
          exact ⟨[], q₂, (l.toMultidigraph.isDipath_nil_iff).mpr rfl, hq₂, by simpa using hqEq⟩
        · have hsrc_a : (series l r).toMultidigraph.src a = fL u := hq.2.2.1 a rfl
          cases a with
          | inr a₂ =>
            exact absurd hsrc_a.symm (hfL_ne_fR_of_ne_sink u (r.toMultidigraph.src a₂) hut)
          | inl a₁ =>
            have hsrc₁ : l.toMultidigraph.src a₁ = u := hml_inj hsrc_a
            obtain ⟨q₁, q₂, hq₁, hq₂, hqEq⟩ := ih hq.tail
            have hnd : (u :: (a₁ :: q₁).map l.toMultidigraph.tgt).Nodup := by
              have h1 := hq.2.1
              rw [hqEq] at h1
              have hsub : (fL u ::
                  (Sum.inl a₁ :: q₁.map Sum.inl).map (series l r).toMultidigraph.tgt) <+
                  (fL u ::
                    (Sum.inl a₁ :: (q₁.map Sum.inl ++ q₂.map Sum.inr)).map
                      (series l r).toMultidigraph.tgt) := by
                rw [List.map_cons, List.map_cons, List.map_append]
                exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _
                  (List.sublist_append_left _ _))
              have hnd' := h1.sublist hsub
              have hmap : fL u ::
                  (Sum.inl a₁ :: q₁.map Sum.inl).map (series l r).toMultidigraph.tgt =
                  (u :: (a₁ :: q₁).map l.toMultidigraph.tgt).map fL := by
                simp only [List.map_cons, List.map_map]
                rfl
              rw [hmap] at hnd'
              exact hnd'.of_map _
            have hw : l.toMultidigraph.IsArcWalk u l.sink (a₁ :: q₁) :=
              hq₁.isArcWalk.cons hsrc₁ rfl
            exact ⟨a₁ :: q₁, q₂, (l.toMultidigraph.isDipath_iff_isArcWalk_and_nodup).mpr ⟨hw, hnd⟩,
              hq₂, by simp [hqEq]⟩
    exact hsplit_left (hml_s.symm ▸ hp)
  · rintro ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    have hp₁ne := ne_nil_of_isDipath hp₁
    have hp₂ne := ne_nil_of_isDipath hp₂
    have hch₁ : (p₁.map Sum.inl).IsChain
        (fun a b => (series l r).toMultidigraph.tgt a = (series l r).toMultidigraph.src b) := by
      rw [List.isChain_map]
      exact hp₁.1.imp fun {a b} hab => congrArg fL hab
    have hch₂ : (p₂.map Sum.inr).IsChain
        (fun a b => (series l r).toMultidigraph.tgt a = (series l r).toMultidigraph.src b) := by
      rw [List.isChain_map]
      exact hp₂.1.imp fun {a b} hab => congrArg fR hab
    have hch : (p₁.map Sum.inl ++ p₂.map Sum.inr).IsChain
        (fun a b => (series l r).toMultidigraph.tgt a = (series l r).toMultidigraph.src b) := by
      rw [List.isChain_append]
      refine ⟨hch₁, hch₂, fun a ha b hb => ?_⟩
      rw [List.getLast?_map] at ha
      rw [List.head?_map] at hb
      cases hl1 : p₁.getLast? with
      | none => simp [hl1] at ha
      | some a₁ =>
        cases hh2 : p₂.head? with
        | none => simp [hh2] at hb
        | some b₂ =>
          simp only [hl1, Option.map_some, Option.mem_def, Option.some.injEq] at ha
          simp only [hh2, Option.map_some, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb
          rw [htgt_inl, hsrc_inr, hp₁.2.2.2.2 a₁ hl1, hp₂.2.2.1 b₂ hh2, hml_t]
    have hnd : ((series l r).source ::
        (p₁.map Sum.inl ++ p₂.map Sum.inr).map (series l r).toMultidigraph.tgt).Nodup := by
      rw [List.map_append, ← List.cons_append, List.nodup_append]
      have hnd₁ : ((series l r).source ::
          (p₁.map Sum.inl).map (series l r).toMultidigraph.tgt).Nodup := by
        have hmap : (series l r).source :: (p₁.map Sum.inl).map (series l r).toMultidigraph.tgt =
            (l.source :: p₁.map l.toMultidigraph.tgt).map fL := by
          rw [List.map_cons, hml_s, List.map_map, List.map_map]; rfl
        rw [hmap]
        exact hp₁.2.1.map hml_inj
      have hnd₂ : ((p₂.map Sum.inr).map (series l r).toMultidigraph.tgt).Nodup := by
        have hmap : (p₂.map Sum.inr).map (series l r).toMultidigraph.tgt =
            (p₂.map r.toMultidigraph.tgt).map fR := by
          rw [List.map_map, List.map_map]; rfl
        rw [hmap]
        exact (List.nodup_cons.mp hp₂.2.1).2.map hmr_inj
      refine ⟨hnd₁, hnd₂, ?_⟩
      intro v hv₁ w hw₂ hEq
      subst hEq
      rw [List.mem_map] at hw₂
      obtain ⟨e₂, he₂, rfl⟩ := hw₂
      rw [List.mem_map] at he₂
      obtain ⟨a₂, _, rfl⟩ := he₂
      have hne_s : r.toMultidigraph.tgt a₂ ≠ r.source :=
        (Multidigraph.isSource_iff _ _).mp r.isSource_source a₂
      rw [htgt_inr] at hv₁
      rcases List.mem_cons.mp hv₁ with hsrc | hmem₁
      · exact hfL_ne_fR_of_ne_src l.source (r.toMultidigraph.tgt a₂) hne_s (hml_s.trans hsrc.symm)
      · rw [List.mem_map] at hmem₁
        obtain ⟨e₁, he₁, hEq₁⟩ := hmem₁
        rw [List.mem_map] at he₁
        obtain ⟨a₁, _, rfl⟩ := he₁
        rw [htgt_inl] at hEq₁
        exact hfL_ne_fR_of_ne_src (l.toMultidigraph.tgt a₁) (r.toMultidigraph.tgt a₂) hne_s hEq₁
    refine ⟨hch, hnd, ?_, ?_, ?_⟩
    · intro a ha
      rw [List.head?_append_of_ne_nil _ (by simp [hp₁ne]), List.head?_map] at ha
      cases hh1 : p₁.head? with
      | none => simp [hh1] at ha
      | some a₁ =>
        simp only [hh1, Option.map_some, Option.mem_def, Option.some.injEq] at ha
        subst ha
        rw [hsrc_inl, hp₁.2.2.1 a₁ hh1, hml_s]
    · intro hnil
      exact absurd (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).1) hp₁ne
    · intro a ha
      rw [List.getLast?_append_of_ne_nil _ (by simp [hp₂ne]), List.getLast?_map] at ha
      cases hl2 : p₂.getLast? with
      | none => simp [hl2] at ha
      | some a₂ =>
        simp only [hl2, Option.map_some, Option.mem_def, Option.some.injEq] at ha
        subst ha
        rw [htgt_inr, hp₂.2.2.2.2 a₂ hl2, hmr_t]

/-- Every ASP multidigraph admits at least one simple `source`–`sink` path. -/
theorem exists_isDipath : ∀ t : ASPTree, ∃ p : List t.Arc,
    t.toMultidigraph.IsDipath t.source t.sink p
  | leaf => ⟨[()], (isDipath_leaf_iff [()]).mpr rfl⟩
  | parallel l r =>
    let ⟨p₁, hp₁⟩ := exists_isDipath l
    ⟨p₁.map Sum.inl, (isDipath_parallel_iff l r _).mpr (Or.inl ⟨p₁, hp₁, rfl⟩)⟩
  | series l r =>
    let ⟨p₁, hp₁⟩ := exists_isDipath l
    let ⟨p₂, hp₂⟩ := exists_isDipath r
    ⟨p₁.map Sum.inl ++ p₂.map Sum.inr,
      (isDipath_series_iff l r _).mpr ⟨p₁, p₂, hp₁, hp₂, rfl⟩⟩

/-! ### Disjoint-sum `recoveryDiff` and `pathCost` algebra -/

/-- Disjoint-sum `recoveryDiff` identity. -/
theorem recoveryDiff_map_inl_inl {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x y : List α) :
    Multidigraph.recoveryDiff (x.map (Sum.inl : α → α ⊕ β)) (y.map Sum.inl) =
      Multidigraph.recoveryDiff x y :=
  Multidigraph.recoveryDiff_map_injective Sum.inl_injective x y

/-- Disjoint-sum `recoveryDiff` identity. -/
theorem recoveryDiff_map_inr_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x y : List β) :
    Multidigraph.recoveryDiff (x.map (Sum.inr : β → α ⊕ β)) (y.map Sum.inr) =
      Multidigraph.recoveryDiff x y :=
  Multidigraph.recoveryDiff_map_injective Sum.inr_injective x y

/-- Disjoint-sum `recoveryDiff` identity. -/
theorem recoveryDiff_map_inl_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : List α) {y : List β} (hy : y.Nodup) :
    Multidigraph.recoveryDiff (x.map (Sum.inl : α → α ⊕ β)) (y.map Sum.inr) = y.length := by
  rw [Multidigraph.recoveryDiff_eq_length_of_disjoint (hy.map Sum.inr_injective), List.length_map]
  intro e he hmem
  rw [List.mem_map] at he hmem
  obtain ⟨_, _, rfl⟩ := he
  obtain ⟨_, _, h⟩ := hmem
  cases h

/-- Disjoint-sum `recoveryDiff` identity. -/
theorem recoveryDiff_map_inr_inl {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : List β) {y : List α} (hy : y.Nodup) :
    Multidigraph.recoveryDiff (x.map (Sum.inr : β → α ⊕ β)) (y.map Sum.inl) = y.length := by
  rw [Multidigraph.recoveryDiff_eq_length_of_disjoint (hy.map Sum.inl_injective), List.length_map]
  intro e he hmem
  rw [List.mem_map] at he hmem
  obtain ⟨_, _, rfl⟩ := he
  obtain ⟨_, _, h⟩ := hmem
  cases h

/-- Disjoint-sum `recoveryDiff` identity. -/
theorem recoveryDiff_series_append {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x₁ y₁ : List α) (x₂ y₂ : List β) :
    Multidigraph.recoveryDiff (x₁.map Sum.inl ++ x₂.map Sum.inr)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Multidigraph.recoveryDiff x₁ y₁ + Multidigraph.recoveryDiff x₂ y₂ := by
  rw [Multidigraph.recoveryDiff_append_right_of_disjoint]
  · rw [Multidigraph.recoveryDiff_append_left_disjoint,
      Multidigraph.recoveryDiff_prepend_left_disjoint,
      recoveryDiff_map_inl_inl, recoveryDiff_map_inr_inr]
    · intro e he hmem
      rw [List.mem_map] at he hmem
      obtain ⟨_, _, rfl⟩ := he; obtain ⟨_, _, h⟩ := hmem; cases h
    · intro e he hmem
      rw [List.mem_map] at he hmem
      obtain ⟨_, _, rfl⟩ := he; obtain ⟨_, _, h⟩ := hmem; cases h
  · intro e he hmem
    rw [List.mem_map] at he hmem
    obtain ⟨_, _, rfl⟩ := he; obtain ⟨_, _, h⟩ := hmem; cases h

/-! ### Finiteness and acyclicity of every realized ASP multidigraph -/

/-- Every realized ASP multidigraph has finitely many vertices. -/
instance instFiniteVertex : ∀ t : ASPTree, Finite t.Vertex
  | leaf => inferInstanceAs (Finite Bool)
  | parallel l r => by
    let _ : Finite l.Vertex := instFiniteVertex l
    let _ : Finite r.Vertex := instFiniteVertex r
    let _ : Fintype l.Vertex := Fintype.ofFinite l.Vertex
    let _ : Fintype r.Vertex := Fintype.ofFinite r.Vertex
    let f : (parallel l r).Vertex → Option (Option (l.Vertex ⊕ r.Vertex)) := fun v =>
      match v with
      | ParallelVertex.source => none
      | ParallelVertex.sink => some none
      | ParallelVertex.left x _ _ => some (some (Sum.inl x))
      | ParallelVertex.right y _ _ => some (some (Sum.inr y))
    have hf : Function.Injective f := by
      intro a b h
      cases a <;> cases b <;> simp [f] at h <;> subst_vars <;> rfl
    exact Finite.of_injective f hf
  | series l r => by
    let _ : Finite l.Vertex := instFiniteVertex l
    let _ : Finite r.Vertex := instFiniteVertex r
    let _ : Fintype l.Vertex := Fintype.ofFinite l.Vertex
    let _ : Fintype r.Vertex := Fintype.ofFinite r.Vertex
    let f : (series l r).Vertex → Option (l.Vertex ⊕ r.Vertex) := fun v =>
      match v with
      | SeriesVertex.mid => none
      | SeriesVertex.left x _ => some (Sum.inl x)
      | SeriesVertex.right y _ => some (Sum.inr y)
    have hf : Function.Injective f := by
      intro a b h
      cases a <;> cases b <;> simp [f] at h <;> subst_vars <;> rfl
    exact Finite.of_injective f hf

private theorem exists_strict_rank : ∀ t : ASPTree,
    ∃ (rank : t.Vertex → ℕ) (M : ℕ),
      (∀ v, rank v ≤ M) ∧
      ∀ e : t.Arc, rank (t.toMultidigraph.src e) < rank (t.toMultidigraph.tgt e)
  | leaf =>
    ⟨(fun b : Bool => if b then 1 else 0 : leaf.Vertex → ℕ), 1,
      fun b => by cases b <;> simp, fun _ => Nat.zero_lt_one⟩
  | parallel l r => by
    obtain ⟨rL, ML, hML, hL⟩ := exists_strict_rank l
    obtain ⟨rR, MR, hMR, hR⟩ := exists_strict_rank r
    let _ : DecidableEq l.Vertex := l.instDecidableEqVertex
    let _ : DecidableEq r.Vertex := r.instDecidableEqVertex
    let M := max ML MR + 2
    let rk : (parallel l r).Vertex → ℕ := fun v =>
      match v with
      | ParallelVertex.source => 0
      | ParallelVertex.sink => M
      | ParallelVertex.left x _ _ => rL x + 1
      | ParallelVertex.right y _ _ => rR y + 1
    refine ⟨rk, M, ?_, ?_⟩
    · intro v
      cases v with
      | source => exact Nat.zero_le M
      | sink => exact le_rfl
      | left x _ _ => have := hML x; dsimp only [rk, M]; omega
      | right y _ _ => have := hMR y; dsimp only [rk, M]; omega
    · intro e
      cases e with
      | inl e₁ =>
        have hsrc_nt := (Multidigraph.isSink_iff _ _).mp l.isSink_sink e₁
        have htgt_ns := (Multidigraph.isSource_iff _ _).mp l.isSource_source e₁
        have he := hL e₁
        have hb := hML (l.toMultidigraph.src e₁)
        change rk (ParallelVertex.mapLeft (l.toMultidigraph.src e₁)) <
          rk (ParallelVertex.mapLeft (l.toMultidigraph.tgt e₁))
        unfold ParallelVertex.mapLeft
        simp only [hsrc_nt, htgt_ns, ↓reduceDIte]
        split_ifs <;> dsimp only [rk, M] <;> omega
      | inr e₂ =>
        have hsrc_nt := (Multidigraph.isSink_iff _ _).mp r.isSink_sink e₂
        have htgt_ns := (Multidigraph.isSource_iff _ _).mp r.isSource_source e₂
        have he := hR e₂
        have hb := hMR (r.toMultidigraph.src e₂)
        change rk (ParallelVertex.mapRight (r.toMultidigraph.src e₂)) <
          rk (ParallelVertex.mapRight (r.toMultidigraph.tgt e₂))
        unfold ParallelVertex.mapRight
        simp only [hsrc_nt, htgt_ns, ↓reduceDIte]
        split_ifs <;> dsimp only [rk, M] <;> omega
  | series l r => by
    obtain ⟨rL, ML, hML, hL⟩ := exists_strict_rank l
    obtain ⟨rR, MR, hMR, hR⟩ := exists_strict_rank r
    let _ : DecidableEq l.Vertex := l.instDecidableEqVertex
    let _ : DecidableEq r.Vertex := r.instDecidableEqVertex
    let M := ML + MR + 2
    let rk : (series l r).Vertex → ℕ := fun v =>
      match v with
      | SeriesVertex.left x _ => rL x
      | SeriesVertex.mid => ML + 1
      | SeriesVertex.right y _ => ML + 2 + rR y
    refine ⟨rk, M, ?_, ?_⟩
    · intro v
      cases v with
      | left x _ => have := hML x; dsimp only [rk, M]; omega
      | mid => dsimp only [rk, M]; omega
      | right y _ => have := hMR y; dsimp only [rk, M]; omega
    · intro e
      cases e with
      | inl e₁ =>
        have hsrc_nt := (Multidigraph.isSink_iff _ _).mp l.isSink_sink e₁
        have he := hL e₁
        have hb := hML (l.toMultidigraph.src e₁)
        change rk (SeriesVertex.mapLeft (l.toMultidigraph.src e₁)) <
          rk (SeriesVertex.mapLeft (l.toMultidigraph.tgt e₁))
        unfold SeriesVertex.mapLeft
        simp only [hsrc_nt, ↓reduceDIte]
        split_ifs <;> dsimp only [rk] <;> omega
      | inr e₂ =>
        have htgt_ns := (Multidigraph.isSource_iff _ _).mp r.isSource_source e₂
        have he := hR e₂
        change rk (SeriesVertex.mapRight (r.toMultidigraph.src e₂)) <
          rk (SeriesVertex.mapRight (r.toMultidigraph.tgt e₂))
        unfold SeriesVertex.mapRight
        simp only [htgt_ns, ↓reduceDIte]
        split_ifs <;> dsimp only [rk] <;> omega

/-- Every arc series-parallel multidigraph is acyclic (`main.tex`, Section 2.3). -/
theorem isAcyclic (t : ASPTree) : t.toMultidigraph.IsAcyclic := by
  obtain ⟨rk, _, _, hrk⟩ := exists_strict_rank t
  rw [t.toMultidigraph.isAcyclic_iff]
  refine Relation.acyclic_of_rank (f := rk) fun u v huv => ?_
  obtain ⟨e, rfl, rfl⟩ := (t.toMultidigraph.toDigraph_adj).mp huv
  exact hrk e

end ASPTree

end Papers.arxiv_2309_02816
