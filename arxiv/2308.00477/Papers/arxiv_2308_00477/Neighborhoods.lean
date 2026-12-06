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

public import PaperLib.Logic.NeighborhoodModal.Defs
public import Papers.arxiv_2308_00477.Examples

/-!
# Multi-Agent Neighborhood Frames and Generalized Chromatic Hypergraphs

This module formalizes Section 4.3 of Éric Goubault, Roman Kniazev,
and Jérémy Ledent, *A many-sorted epistemic logic for chromatic hypergraphs* (`arXiv:2308.00477v1`),
on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms:
1. **Multi-agent neighborhood frames (Definition 31)**: `MultiAgentNeighborhoodFrame`, the per-agent
   bridge `toAgentNeighborhoodFrame` to `PaperLib`'s `_root_.NeighborhoodFrame`, and equivalence
   between the world-in-all-neighborhoods property (`IsWorldInAllNeighborhoods`) and per-agent
   reflexivity (`NeighborhoodFrame.IsReflexive`).
2. **Generalized chromatic hypergraphs**: `GeneralizedChromaticHypergraph`, obtained by dropping the
   functionality requirement from `ChromaticHypergraph` while retaining surjectivity (`inc_surj`)
   and non-emptiness (`exists_inc`), together with the canonical embedding
   `ChromaticHypergraph.toGeneralized`.
3. **Dual multi-agent neighborhood frame and reflexivity**: `edgesOfView`, the dual neighborhood
   frame `toMultiAgentNeighborhoodFrame`, proofs of `IsWorldInAllNeighborhoods` and per-agent
   reflexivity, and a counterexample `exists_multiAgentNeighborhoodFrame_not_from_hypergraph`
   showing that non-reflexive multi-agent neighborhood frames cannot arise from generalized
   chromatic hypergraphs.
4. **Shared-memory 2-cell binary example**: `MemoryCell`, `SharedMemoryState`, `SharedMemoryView`,
   `sharedMemoryHypergraph`, proof of non-functionality (`sharedMemoryHypergraph_not_functional`),
   explicit neighborhood computation at `(false, true)` (`(0, 1)`), and formalization of the
   corrected state at `arxiv.tex:999`.

## Main declarations
- `Papers.arxiv_2308_00477.MultiAgentNeighborhoodFrame`,
  `MultiAgentNeighborhoodFrame.toAgentNeighborhoodFrame`,
  `MultiAgentNeighborhoodFrame.IsWorldInAllNeighborhoods`,
  `MultiAgentNeighborhoodFrame.isWorldInAllNeighborhoods_iff_forall_isReflexive`
- `Papers.arxiv_2308_00477.GeneralizedChromaticHypergraph`,
  `ChromaticHypergraph.toGeneralized`
- `Papers.arxiv_2308_00477.GeneralizedChromaticHypergraph.edgesOfView`,
  `GeneralizedChromaticHypergraph.toMultiAgentNeighborhoodFrame`,
  `GeneralizedChromaticHypergraph.isWorldInAllNeighborhoods_toMultiAgentNeighborhoodFrame`,
  `GeneralizedChromaticHypergraph.isReflexive_toAgentNeighborhoodFrame`,
  `Papers.arxiv_2308_00477.exists_multiAgentNeighborhoodFrame_not_from_hypergraph`
- `Papers.arxiv_2308_00477.MemoryCell`, `SharedMemoryState`, `SharedMemoryView`,
  `Papers.arxiv_2308_00477.sharedMemoryHypergraph`,
  `Papers.arxiv_2308_00477.sharedMemoryHypergraph_not_functional`,
  `Papers.arxiv_2308_00477.sharedMemoryHypergraph_nbhd_false_true`

## Source correspondence
- Section 4.3, Definition 31 (`arxiv.tex:965–971`) ↔ `MultiAgentNeighborhoodFrame`,
  `MultiAgentNeighborhoodFrame.toAgentNeighborhoodFrame`,
  `MultiAgentNeighborhoodFrame.IsWorldInAllNeighborhoods`,
  `MultiAgentNeighborhoodFrame.isWorldInAllNeighborhoods_iff_forall_isReflexive`
- Section 4.3 (`arxiv.tex:958`) ↔ `GeneralizedChromaticHypergraph`,
  `ChromaticHypergraph.toGeneralized`, `ChromaticHypergraph.toGeneralized_inc_iff`,
  `ChromaticHypergraph.toGeneralized_inc_unique`
- Section 4.3 (`arxiv.tex:997–1005`) ↔ `GeneralizedChromaticHypergraph.edgesOfView`,
  `GeneralizedChromaticHypergraph.toMultiAgentNeighborhoodFrame`,
  `GeneralizedChromaticHypergraph.mem_of_mem_toMultiAgentNeighborhoodFrame`,
  `GeneralizedChromaticHypergraph.isWorldInAllNeighborhoods_toMultiAgentNeighborhoodFrame`,
  `GeneralizedChromaticHypergraph.isReflexive_toAgentNeighborhoodFrame`,
  `exists_multiAgentNeighborhoodFrame_not_from_hypergraph`
- Section 4.3, 2-cell shared-memory example (`arxiv.tex:973–1002`) ↔ `MemoryCell`,
  `SharedMemoryState`, `SharedMemoryView`, `SharedMemoryState.readCell`,
  `sharedMemoryHypergraph`, `sharedMemoryHypergraph_not_functional`,
  `sharedMemoryHypergraph_inc_both_iff`,
  `not_sharedMemoryHypergraph_inc_false_false_right_true`,
  `sharedMemoryHypergraph_inc_false_true_iff`,
  `sharedMemoryHypergraph_edgesOfView_left_false`,
  `sharedMemoryHypergraph_edgesOfView_right_true`,
  `sharedMemoryHypergraph_nbhd_false_true`

## Formalization Notes
- `arxiv.tex:999` (`arXiv:2308.00477v1`, Section 4.3): prints
  `"the hyperedge/state $s = (0,a)$ contains two vertices of agent~$a$: $(a,L,0)$ and $(a,R,1)$"`,
  which is a typographical slip for $s = (0, 1)$ (already stated as $(0, 1)$ at
  `arxiv.tex:979–982`). Formalized with the intended state `(false, true)` and proved sharp via
  `sharedMemoryHypergraph_inc_both_iff`, `not_sharedMemoryHypergraph_inc_false_false_right_true`,
  and `sharedMemoryHypergraph_inc_false_true_iff`.
-/

public section

namespace Papers.arxiv_2308_00477

universe u v

/-! ### Multi-Agent Neighborhood Frames and Reflexivity -/

/-- A multi-agent neighborhood frame `(S, {N_a}_{a ∈ A})` consists of a type `State` of states
and, for each agent `a : A`, a local neighborhood function assigning a family of subsets of
`State` to each state. -/
structure MultiAgentNeighborhoodFrame (A : Type u) : Type (max u (v + 1)) where
  /-- The carrier type of states (worlds). -/
  State : Type v
  /-- Local neighborhood function $N_a : S \to \mathcal{P}(\mathcal{P}(S))$ for each agent. -/
  nbhd : A → State → Set (Set State)

namespace MultiAgentNeighborhoodFrame

variable {A : Type u} (F : MultiAgentNeighborhoodFrame.{u, v} A)

/-- The single-agent `_root_.NeighborhoodFrame` on `F.State` induced by agent `a`'s local
neighborhood function `F.nbhd a`. -/
def toAgentNeighborhoodFrame (a : A) : _root_.NeighborhoodFrame F.State :=
  _root_.NeighborhoodFrame.ofLocal (F.nbhd a)

/-- Definitional expansion of `MultiAgentNeighborhoodFrame.toAgentNeighborhoodFrame`. -/
lemma toAgentNeighborhoodFrame_def (a : A) :
    F.toAgentNeighborhoodFrame a = _root_.NeighborhoodFrame.ofLocal (F.nbhd a) :=
  toAgentNeighborhoodFrame.eq_def F a

/-- Recovering the local neighborhood function from `F.toAgentNeighborhoodFrame a` yields
`F.nbhd a`. -/
@[simp, grind =] theorem toAgentNeighborhoodFrame_toLocal (a : A) :
    (F.toAgentNeighborhoodFrame a).toLocal = F.nbhd a := by
  rw [toAgentNeighborhoodFrame_def, _root_.NeighborhoodFrame.toLocal_ofLocal]

/-- Membership characterization for `(F.toAgentNeighborhoodFrame a).box`: a state `s` belongs to
the box of `X` if and only if `X` is an `a`-neighborhood of `s`. -/
@[simp, grind =] theorem mem_toAgentNeighborhoodFrame_box_iff (a : A) (X : Set F.State)
    (s : F.State) :
    s ∈ (F.toAgentNeighborhoodFrame a).box X ↔ X ∈ F.nbhd a s := by
  rw [toAgentNeighborhoodFrame_def, _root_.NeighborhoodFrame.mem_ofLocal_box_iff]

/-- A multi-agent neighborhood frame has the world-in-all-neighborhoods property when every state
belongs to all of its neighborhoods for every agent. -/
def IsWorldInAllNeighborhoods : Prop :=
  ∀ (a : A) (s : F.State) (U : Set F.State), U ∈ F.nbhd a s → s ∈ U

/-- Definitional expansion of `MultiAgentNeighborhoodFrame.IsWorldInAllNeighborhoods`. -/
lemma isWorldInAllNeighborhoods_def :
    F.IsWorldInAllNeighborhoods =
      (∀ (a : A) (s : F.State) (U : Set F.State), U ∈ F.nbhd a s → s ∈ U) :=
  IsWorldInAllNeighborhoods.eq_def F

/-- Characterization of `MultiAgentNeighborhoodFrame.IsWorldInAllNeighborhoods`. -/
@[simp, grind =] theorem isWorldInAllNeighborhoods_iff :
    F.IsWorldInAllNeighborhoods ↔
      ∀ (a : A) (s : F.State) (U : Set F.State), U ∈ F.nbhd a s → s ∈ U :=
  Iff.rfl

/-- A multi-agent neighborhood frame satisfies `IsWorldInAllNeighborhoods` if and only if every
agent's induced single-agent neighborhood frame is reflexive. -/
theorem isWorldInAllNeighborhoods_iff_forall_isReflexive :
    F.IsWorldInAllNeighborhoods ↔ ∀ a : A, (F.toAgentNeighborhoodFrame a).IsReflexive := by
  rw [isWorldInAllNeighborhoods_def]
  simp only [_root_.NeighborhoodFrame.isReflexive_iff, Set.subset_def,
    mem_toAgentNeighborhoodFrame_box_iff]
  exact ⟨fun h a U s hs => h a s U hs, fun h a s U hs => h a U s hs⟩

end MultiAgentNeighborhoodFrame

/-! ### Generalized Chromatic Hypergraphs -/

/-- A generalized chromatic hypergraph over agent type `A` replaces the partial functional
projection of a chromatic hypergraph with an incidence relation `inc a e v` (backed by
`incSet a : Set (Edge × View a)`) while retaining surjectivity (`inc_surj`) and non-emptiness
(`exists_inc`). -/
structure GeneralizedChromaticHypergraph (A : Type u) : Type (max u (v + 1)) where
  /-- The type of hyperedges (worlds). -/
  Edge : Type v
  /-- For each agent `a`, the type of views (vertices of color `a`). -/
  View : A → Type v
  /-- Incidence set between hyperedges and views of color `a`. -/
  incSet : ∀ a : A, Set (Edge × View a)
  /-- Surjectivity: every view of agent `a` is incident to at least one hyperedge. -/
  inc_surj : ∀ (a : A) (v : View a), ∃ e : Edge, (e, v) ∈ incSet a
  /-- Non-emptiness: every hyperedge has at least one incident agent view. -/
  exists_inc : ∀ e : Edge, ∃ (a : A) (v : View a), (e, v) ∈ incSet a

/-- Curried incidence predicate `H.inc a e v` on a generalized chromatic hypergraph. -/
def GeneralizedChromaticHypergraph.inc {A : Type u}
    (H : GeneralizedChromaticHypergraph.{u, v} A) (a : A) (e : H.Edge) (v : H.View a) : Prop :=
  (e, v) ∈ H.incSet a

lemma GeneralizedChromaticHypergraph.inc_def {A : Type u}
    (H : GeneralizedChromaticHypergraph.{u, v} A) (a : A) (e : H.Edge) (v : H.View a) :
    H.inc a e v = ((e, v) ∈ H.incSet a) :=
  inc.eq_def H a e v

namespace ChromaticHypergraph

/-- Every hyperedge of a chromatic hypergraph has at least one agent `a` and view `v` with
`H.proj a e = some v`. -/
theorem exists_proj_eq_some {A : Type u} (H : ChromaticHypergraph.{u, v} A) (e : H.Edge) :
    ∃ (a : A) (v : H.View a), H.proj a e = some v := by
  rcases H.exists_proj_isSome e with ⟨a, ha⟩
  rcases Option.isSome_iff_exists.1 ha with ⟨v, hv⟩
  exact ⟨a, v, hv⟩

/-- View a chromatic hypergraph as a generalized chromatic hypergraph whose incidence relation is
given by the graph of its partial projection `proj`. -/
@[expose] def toGeneralized {A : Type u} (H : ChromaticHypergraph.{u, v} A) :
    GeneralizedChromaticHypergraph.{u, v} A where
  Edge := H.Edge
  View := H.View
  incSet a := {p | H.proj a p.1 = some p.2}
  inc_surj := H.proj_surj
  exists_inc := H.exists_proj_eq_some

/-- Incidence in `H.toGeneralized` holds if and only if `H.proj a e = some v`. -/
@[simp, grind =] theorem toGeneralized_inc_iff {A : Type u} (H : ChromaticHypergraph.{u, v} A)
    (a : A) (e : H.Edge) (v : H.View a) :
    H.toGeneralized.inc a e v ↔ H.proj a e = some v :=
  Iff.rfl

/-- Incidence in `H.toGeneralized` is functional in the view argument: each hyperedge `e` is
incident to at most one view of each agent `a`. -/
theorem toGeneralized_inc_unique {A : Type u} (H : ChromaticHypergraph.{u, v} A) {a : A}
    {e : H.Edge} {v₁ v₂ : H.View a} (h₁ : H.toGeneralized.inc a e v₁)
    (h₂ : H.toGeneralized.inc a e v₂) : v₁ = v₂ := by
  rw [ChromaticHypergraph.toGeneralized_inc_iff H] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

end ChromaticHypergraph

/-! ### Dual Multi-Agent Neighborhood Frame and Non-Exhaustiveness -/

namespace GeneralizedChromaticHypergraph

variable {A : Type u} (H : GeneralizedChromaticHypergraph.{u, v} A)

/-- The set $E(v)$ of hyperedges incident to view `v : H.View a` of agent `a`. -/
def edgesOfView (a : A) (v : H.View a) : Set H.Edge := {e | H.inc a e v}

/-- Definitional expansion of `GeneralizedChromaticHypergraph.edgesOfView`. -/
lemma edgesOfView_def (a : A) (v : H.View a) :
    H.edgesOfView a v = {e | H.inc a e v} :=
  edgesOfView.eq_def H a v

/-- Membership characterization for `GeneralizedChromaticHypergraph.edgesOfView`. -/
@[simp, grind =] theorem mem_edgesOfView_iff (a : A) (v : H.View a) (e : H.Edge) :
    e ∈ H.edgesOfView a v ↔ H.inc a e v :=
  Iff.rfl

/-- By surjectivity (`inc_surj`), every view `v` of agent `a` has a nonempty edge set `E(v)`. -/
theorem edgesOfView_nonempty (a : A) (v : H.View a) : (H.edgesOfView a v).Nonempty :=
  H.inc_surj a v

/-- The dual multi-agent neighborhood frame associated with a generalized chromatic hypergraph:
states are hyperedges, and agent `a`'s neighborhoods at `e` are the sets `E(v)` for views `v`
incident to `e`. -/
@[expose, reducible] def toMultiAgentNeighborhoodFrame :
    MultiAgentNeighborhoodFrame.{u, v} A where
  State := H.Edge
  nbhd a e := {U | ∃ v : H.View a, H.inc a e v ∧ U = H.edgesOfView a v}

/-- The state carrier of `H.toMultiAgentNeighborhoodFrame` is `H.Edge`. -/
theorem toMultiAgentNeighborhoodFrame_state :
    H.toMultiAgentNeighborhoodFrame.State = H.Edge :=
  rfl

/-- Membership characterization for `H.toMultiAgentNeighborhoodFrame.nbhd`. -/
@[simp] theorem mem_toMultiAgentNeighborhoodFrame_nbhd_iff (a : A) (e : H.Edge)
    (U : Set H.Edge) :
    U ∈ H.toMultiAgentNeighborhoodFrame.nbhd a e ↔
      ∃ v : H.View a, H.inc a e v ∧ U = H.edgesOfView a v :=
  Iff.rfl

/-- Every `a`-neighborhood `U` of `e` in `H.toMultiAgentNeighborhoodFrame` contains `e`. -/
theorem mem_of_mem_toMultiAgentNeighborhoodFrame {a : A} {e : H.Edge} {U : Set H.Edge}
    (hU : U ∈ H.toMultiAgentNeighborhoodFrame.nbhd a e) : e ∈ U := by
  rcases (H.mem_toMultiAgentNeighborhoodFrame_nbhd_iff a e U).1 hU with ⟨v, hv, rfl⟩
  exact (H.mem_edgesOfView_iff a v e).2 hv

/-- By non-emptiness (`exists_inc`), every hyperedge has at least one agent with a nonempty family
of neighborhoods in `H.toMultiAgentNeighborhoodFrame`. -/
theorem exists_nbhd_nonempty (e : H.Edge) :
    ∃ a : A, (H.toMultiAgentNeighborhoodFrame.nbhd a e).Nonempty := by
  rcases H.exists_inc e with ⟨a, v, hv⟩
  exact ⟨a, H.edgesOfView a v, v, hv, rfl⟩

/-- The dual neighborhood frame of any generalized chromatic hypergraph satisfies the
world-in-all-neighborhoods property. -/
theorem isWorldInAllNeighborhoods_toMultiAgentNeighborhoodFrame :
    H.toMultiAgentNeighborhoodFrame.IsWorldInAllNeighborhoods := by
  rw [MultiAgentNeighborhoodFrame.isWorldInAllNeighborhoods_def]
  intro a e U hU
  exact H.mem_of_mem_toMultiAgentNeighborhoodFrame hU

/-- Each agent's single-agent neighborhood frame induced by `H.toMultiAgentNeighborhoodFrame` is
reflexive. -/
theorem isReflexive_toAgentNeighborhoodFrame (a : A) :
    (H.toMultiAgentNeighborhoodFrame.toAgentNeighborhoodFrame a).IsReflexive :=
  (MultiAgentNeighborhoodFrame.isWorldInAllNeighborhoods_iff_forall_isReflexive
    H.toMultiAgentNeighborhoodFrame).1
    H.isWorldInAllNeighborhoods_toMultiAgentNeighborhoodFrame a

end GeneralizedChromaticHypergraph

/-- Not every multi-agent neighborhood frame arises from a generalized chromatic hypergraph: for any
nonempty agent type `A`, there exists a frame `F : MultiAgentNeighborhoodFrame.{u, v} A` that fails
`IsWorldInAllNeighborhoods` and cannot coincide with `H.toMultiAgentNeighborhoodFrame` under any
state bijection `e : F.State ≃ H.Edge`. -/
theorem exists_multiAgentNeighborhoodFrame_not_from_hypergraph {A : Type u} [Nonempty A] :
    ∃ F : MultiAgentNeighborhoodFrame.{u, v} A,
      ¬ F.IsWorldInAllNeighborhoods ∧
      ∀ (H : GeneralizedChromaticHypergraph.{u, v} A) (e : F.State ≃ H.Edge),
        ∃ (a : A) (s : F.State),
          F.nbhd a s ≠ (Set.preimage e) '' (H.toMultiAgentNeighborhoodFrame.nbhd a (e s)) := by
  let F : MultiAgentNeighborhoodFrame.{u, v} A :=
    { State := ULift.{v} Unit
      nbhd _ _ := {∅} }
  refine ⟨F, ?_, ?_⟩
  · rw [MultiAgentNeighborhoodFrame.isWorldInAllNeighborhoods_def]
    intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    exact h a (ULift.up ()) ∅ (Set.mem_singleton ∅)
  · intro H e
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨a, ULift.up (), ?_⟩
    intro heq
    have hmem : (∅ : Set F.State) ∈
        (Set.preimage e) '' (H.toMultiAgentNeighborhoodFrame.nbhd a (e (ULift.up ()))) := by
      rw [← heq]
      exact Set.mem_singleton ∅
    rcases hmem with ⟨U, hU, hpre⟩
    have he_mem : e (ULift.up ()) ∈ U := H.mem_of_mem_toMultiAgentNeighborhoodFrame hU
    have hunit : (ULift.up () : F.State) ∈ e ⁻¹' U := he_mem
    rw [hpre] at hunit
    exact hunit

/-! ### Shared-Memory Two-Cell Binary Example -/

/-- The two shared-memory cells `left` ($L$) and `right` ($R$). -/
inductive MemoryCell : Type
  | left | right
  deriving DecidableEq, Repr

instance instFintypeMemoryCell : Fintype MemoryCell where
  elems := {.left, .right}
  complete c := by cases c <;> decide

/-- There are exactly 2 memory cells. -/
@[simp, grind =] theorem card_memoryCell : Fintype.card MemoryCell = 2 := by decide

/-- Global states `(x_L, x_R)` of the 2-cell binary shared memory (`false` = 0, `true` = 1). -/
abbrev SharedMemoryState : Type := Bool × Bool

/-- Local views `(m, b)` of an agent in the 2-cell binary shared-memory model: the assigned cell
`m` and the bit `b` read from that cell. -/
abbrev SharedMemoryView : Type := MemoryCell × Bool

/-- There are 4 possible global shared-memory states. -/
theorem card_sharedMemoryState : Fintype.card SharedMemoryState = 4 := by decide

/-- Each agent has 4 possible local views in the 2-cell binary shared-memory model. -/
theorem card_sharedMemoryView : Fintype.card SharedMemoryView = 4 := by decide

/-- Read the bit stored in memory cell `m` in shared-memory state `s = (x_L, x_R)`. -/
@[expose] def SharedMemoryState.readCell (s : SharedMemoryState) : MemoryCell → Bool
  | .left => s.1
  | .right => s.2

/-- Reading the left cell of `(x_L, x_R)` returns `x_L`. -/
@[simp, grind =] theorem SharedMemoryState.readCell_left (s : SharedMemoryState) :
    s.readCell .left = s.1 := rfl

/-- Reading the right cell of `(x_L, x_R)` returns `x_R`. -/
@[simp, grind =] theorem SharedMemoryState.readCell_right (s : SharedMemoryState) :
    s.readCell .right = s.2 := rfl

/-- The 2-agent generalized chromatic hypergraph modeling two processes accessing a 2-cell binary
shared memory: hyperedges are states `(x_L, x_R)`, views are `(m, b)`, and `(m, b)` is incident to
`s` iff `s.readCell m = b`. -/
@[expose, reducible] def sharedMemoryHypergraph :
    GeneralizedChromaticHypergraph.{0, 0} TwoAgent where
  Edge := SharedMemoryState
  View _ := SharedMemoryView
  incSet _ := {p | p.1.readCell p.2.1 = p.2.2}
  inc_surj _ v := by
    rcases v with ⟨m, b⟩
    cases m
    · exact ⟨(b, false), rfl⟩
    · exact ⟨(false, b), rfl⟩
  exists_inc s := ⟨.a, (.left, s.1), rfl⟩

/-- `sharedMemoryHypergraph` is not functional: in state `(false, true)` (`(0, 1)`), each agent
has two distinct incident views `(.left, false)` and `(.right, true)`. -/
theorem sharedMemoryHypergraph_not_functional (ag : TwoAgent) :
    ∃ e v₁ v₂, v₁ ≠ v₂ ∧
      sharedMemoryHypergraph.inc ag e v₁ ∧ sharedMemoryHypergraph.inc ag e v₂ :=
  ⟨(false, true), (.left, false), (.right, true), by simp, rfl, rfl⟩

/-- A shared-memory state `s` contains both `(.left, false)` and `(.right, true)` if and only if
`s = (false, true)` (`(0, 1)`), confirming that `(0, 1)` is the unique state intended at the
typographical slip `s = (0, a)`. -/
theorem sharedMemoryHypergraph_inc_both_iff (ag : TwoAgent) (s : SharedMemoryState) :
    sharedMemoryHypergraph.inc ag s (.left, false) ∧
        sharedMemoryHypergraph.inc ag s (.right, true) ↔
      s = (false, true) :=
  ⟨fun ⟨hL, hR⟩ => Prod.ext hL hR, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- In state `(false, false)` (`(0, 0)`), the right-cell view `(.right, true)` is not incident to
the hyperedge for any agent `ag`. -/
theorem not_sharedMemoryHypergraph_inc_false_false_right_true (ag : TwoAgent) :
    ¬ sharedMemoryHypergraph.inc ag (false, false) (.right, true) := by
  intro h
  cases h

/-- The views of agent `ag` incident to state `(false, true)` are precisely `(.left, false)` and
`(.right, true)`. -/
theorem sharedMemoryHypergraph_inc_false_true_iff (ag : TwoAgent) (v : SharedMemoryView) :
    sharedMemoryHypergraph.inc ag (false, true) v ↔
      v = (.left, false) ∨ v = (.right, true) := by
  rcases v with ⟨m, b⟩
  simp only [GeneralizedChromaticHypergraph.inc_def, sharedMemoryHypergraph, Set.mem_ofPred_eq]
  cases m <;> cases b <;> simp

/-- The set of hyperedges containing view `(.left, false)` is `{(false, false), (false, true)}`. -/
theorem sharedMemoryHypergraph_edgesOfView_left_false (ag : TwoAgent) :
    sharedMemoryHypergraph.edgesOfView ag (.left, false) =
      {(false, false), (false, true)} := by
  ext ⟨xL, xR⟩
  rw [GeneralizedChromaticHypergraph.mem_edgesOfView_iff]
  simp only [GeneralizedChromaticHypergraph.inc_def, sharedMemoryHypergraph, Set.mem_ofPred_eq,
    SharedMemoryState.readCell_left, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  cases xL <;> cases xR <;> simp

/-- The set of hyperedges containing view `(.right, true)` is `{(false, true), (true, true)}`. -/
theorem sharedMemoryHypergraph_edgesOfView_right_true (ag : TwoAgent) :
    sharedMemoryHypergraph.edgesOfView ag (.right, true) =
      {(false, true), (true, true)} := by
  ext ⟨xL, xR⟩
  rw [GeneralizedChromaticHypergraph.mem_edgesOfView_iff]
  simp only [GeneralizedChromaticHypergraph.inc_def, sharedMemoryHypergraph, Set.mem_ofPred_eq,
    SharedMemoryState.readCell_right, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  cases xL <;> cases xR <;> simp

/-- At state `(false, true)` (`(0, 1)`), the neighborhood family of agent `ag` in the dual frame of
`sharedMemoryHypergraph` is `{{(false, false), (false, true)}, {(false, true), (true, true)}}`. -/
theorem sharedMemoryHypergraph_nbhd_false_true (ag : TwoAgent) :
    sharedMemoryHypergraph.toMultiAgentNeighborhoodFrame.nbhd ag (false, true) =
      {{(false, false), (false, true)}, {(false, true), (true, true)}} := by
  ext U
  rw [GeneralizedChromaticHypergraph.mem_toMultiAgentNeighborhoodFrame_nbhd_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases (sharedMemoryHypergraph_inc_false_true_iff ag v).1 hv with rfl | rfl
    · exact Or.inl (sharedMemoryHypergraph_edgesOfView_left_false ag)
    · exact Or.inr (sharedMemoryHypergraph_edgesOfView_right_true ag)
  · rintro (rfl | rfl)
    · exact ⟨(.left, false), rfl, (sharedMemoryHypergraph_edgesOfView_left_false ag).symm⟩
    · exact ⟨(.right, true), rfl, (sharedMemoryHypergraph_edgesOfView_right_true ag).symm⟩

/-- Every state in the dual neighborhood frame of `sharedMemoryHypergraph` belongs to all of its
neighborhoods, and each agent's induced single-agent neighborhood frame is reflexive. -/
theorem sharedMemoryHypergraph_isReflexive (ag : TwoAgent) :
    (sharedMemoryHypergraph.toMultiAgentNeighborhoodFrame.toAgentNeighborhoodFrame
      ag).IsReflexive :=
  sharedMemoryHypergraph.isReflexive_toAgentNeighborhoodFrame ag

end Papers.arxiv_2308_00477
