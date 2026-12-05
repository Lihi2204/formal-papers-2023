module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Parameterised and Fine-Grained Subgraph Counting Modulo 2

This module defines the combinatorial, graph-theoretic, and parameterised complexity-theoretic
objects from Section 2 of Goldberg and Roth, *Parameterised and Fine-grained Subgraph Counting,
modulo $2$* (`arXiv:2301.01696`):

## Main definitions

* `Papers.arxiv_2301_01696.subgraphCount`, `Papers.arxiv_2301_01696.subgraphParity`:
  exact and modulo-2 counts of subgraphs of `G` isomorphic to `H`.
* `Papers.arxiv_2301_01696.IsSplittingSet`, `Papers.arxiv_2301_01696.matchingSplitNum`,
  `Papers.arxiv_2301_01696.IsMatchingSplittable`, `Papers.arxiv_2301_01696.IsHereditary`:
  matching-split number, matching-splittable classes, and hereditary classes.
* `Papers.arxiv_2301_01696.QColouredGraph`, `Papers.arxiv_2301_01696.inducedEdgeCol`,
  `Papers.arxiv_2301_01696.ColHom`, `Papers.arxiv_2301_01696.ColEmb`,
  `Papers.arxiv_2301_01696.ColSub`: $Q$-coloured graphs, induced edge colourings $c_E$,
  colour-preserving homomorphisms/embeddings, and edge-colourful subgraphs.
* `Papers.arxiv_2301_01696.Fracture`, `Papers.arxiv_2301_01696.fractureGraph`,
  `Papers.arxiv_2301_01696.canonicalCol`: fractures $\rho$, fractured graphs $Q \sharp \rho$,
  and canonical $Q$-colourings $c_\rho$.
* `Papers.arxiv_2301_01696.FPTTuringReducible`, `Papers.arxiv_2301_01696.ParityClique`,
  `Papers.arxiv_2301_01696.ParitySub`, `Papers.arxiv_2301_01696.ParityCpHom`,
  `Papers.arxiv_2301_01696.ParityW1Hard`, `Papers.arxiv_2301_01696.ParityW1Complete`,
  `Papers.arxiv_2301_01696.IsRecursivelyEnumerable`: parameterised Turing reductions
  $\leq^{\mathrm{fpt}}_{\mathrm{T}}$, $\oplus\mathrm{W}[1]$-hardness/completeness, and the
  computational problems $\oplus\textsc{Clique}$, $\oplus\textsc{Sub}(\mathcal{H})$, and
  $\oplus\textsc{cp-Hom}(\mathcal{H})$.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Graph Counting Primitives -/

section GraphCounting

universe u v

variable {V : Type u} {W : Type v}

/-- The set of all subgraphs of `G` that are isomorphic to `H` (`Sub(H → G)`). -/
@[expose]
def SubgraphCopies (H : SimpleGraph V) (G : SimpleGraph W) : Set G.Subgraph :=
  {S : G.Subgraph | Nonempty (S.coe ≃g H)}

/-- The number of subgraphs of `G` isomorphic to `H` (`#Sub(H → G)`). -/
@[expose]
noncomputable def subgraphCount (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {S : G.Subgraph // Nonempty (S.coe ≃g H)}

/-- The parity of the number of subgraphs of `G` isomorphic to `H` (`⊕Sub(H → G)`). -/
@[expose]
noncomputable def subgraphParity (H : SimpleGraph V) (G : SimpleGraph W) : Bool :=
  decide (Odd (subgraphCount H G))

/-- The number of graph homomorphisms from `H` to `G` (`#Hom(H → G)`). -/
@[expose]
noncomputable def homCount (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (H →g G)

/-- The number of graph embeddings (injective homomorphisms) from `H` to `G` (`#Emb(H → G)`). -/
@[expose]
noncomputable def embCount (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {f : H →g G // Function.Injective f}

/-- Isomorphic pattern graphs have the same number of subgraph copies in any host graph. -/
theorem subgraphCount_congr_left {V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}
    {G : SimpleGraph W} (e : H ≃g H') :
    subgraphCount H G = subgraphCount H' G := by
  unfold subgraphCount
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩)

/-- Isomorphic host graphs contain the same number of subgraph copies of any pattern graph. -/
theorem subgraphCount_congr_right {W' : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {G' : SimpleGraph W'} (e : G ≃g G') :
    subgraphCount H G = subgraphCount H G' := by
  unfold subgraphCount
  let mapSub : G.Subgraph → G'.Subgraph := fun S => S.map e.toHom
  let invSub : G'.Subgraph → G.Subgraph := fun S => S.map e.symm.toHom
  have hleft : Function.LeftInverse invSub mapSub := by
    intro S
    ext v w
    · simp only [invSub, mapSub, SimpleGraph.Subgraph.map_verts, Set.mem_image]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hv
        exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
    · simp only [invSub, mapSub, SimpleGraph.Subgraph.map_adj, Relation.Map]
      constructor
      · rintro ⟨a, b, ⟨x, y, hxy, rfl, rfl⟩, rfl, rfl⟩
        simpa using hxy
      · intro hvw
        exact ⟨e v, e w, ⟨v, w, hvw, rfl, rfl⟩, e.symm_apply_apply v, e.symm_apply_apply w⟩
  have hright : Function.RightInverse invSub mapSub := by
    intro S
    ext v w
    · simp only [invSub, mapSub, SimpleGraph.Subgraph.map_verts, Set.mem_image]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hv
        exact ⟨e.symm v, ⟨v, hv, rfl⟩, e.apply_symm_apply v⟩
    · simp only [invSub, mapSub, SimpleGraph.Subgraph.map_adj, Relation.Map]
      constructor
      · rintro ⟨a, b, ⟨x, y, hxy, rfl, rfl⟩, rfl, rfl⟩
        simpa using hxy
      · intro hvw
        exact ⟨e.symm v, e.symm w, ⟨v, w, hvw, rfl, rfl⟩, e.apply_symm_apply v,
          e.apply_symm_apply w⟩
  have hiso : ∀ S : G.Subgraph, Nonempty (S.coe ≃g (mapSub S).coe) := by
    intro S
    refine ⟨{
      toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have : e.symm y.1 = x := by rw [← hxy]; exact e.symm_apply_apply x
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := by
        intro a b
        simp only [mapSub, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.map_adj,
          Relation.Map, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩
          have hax : x = a.1 := e.injective hx
          have hby : y = b.1 := e.injective hy
          subst hax; subst hby
          exact hxy
        · intro hab
          exact ⟨a.1, b.1, hab, rfl, rfl⟩
    }⟩
  refine Nat.card_congr
    { toFun := fun ⟨S, h⟩ => ⟨mapSub S, ⟨(hiso S).some.symm.trans h.some⟩⟩
      invFun := fun ⟨S, h⟩ => ⟨invSub S, ⟨by
        have h' := hiso (invSub S)
        rw [hright S] at h'
        exact h'.some.trans h.some⟩⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (hleft S)
      right_inv := fun ⟨S, _⟩ => Subtype.ext (hright S) }

end GraphCounting

/-! ### Matching-Split Number and Graph Classes -/

section MatchingSplit

universe u

variable {V : Type u}

/-- A graph `H` is a *matching* if every vertex has degree at most `1`. -/
@[expose]
def IsMatchingGraph (H : SimpleGraph V) : Prop :=
  ∀ v u₁ u₂ : V, H.Adj v u₁ → H.Adj v u₂ → u₁ = u₂

/-- A subset `S ⊆ V` is a *splitting set* of `H` if removing `S` leaves a matching, i.e., every
vertex in `H[V \ S]` has degree at most `1`. -/
@[expose]
def IsSplittingSet (H : SimpleGraph V) (S : Set V) : Prop :=
  IsMatchingGraph (H.induce Sᶜ)

/-- `H` has matching-split number at most `B` if there exists a finite splitting set of size
at most `B`. -/
@[expose]
def HasMatchingSplitLe (H : SimpleGraph V) (B : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ B ∧ IsSplittingSet H (S : Set V)

/-- The *matching-split number* of a finite simple graph `H`: the minimum cardinality of a
splitting set of `H`. -/
@[expose]
noncomputable def matchingSplitNum (H : SimpleGraph V) : ℕ :=
  sInf {B : ℕ | HasMatchingSplitLe H B}

theorem hasMatchingSplitLe_matchingSplitNum [Finite V] (H : SimpleGraph V) :
    HasMatchingSplitLe H (matchingSplitNum H) := by
  cases nonempty_fintype V
  refine Nat.sInf_mem (s := {B : ℕ | HasMatchingSplitLe H B}) ?_
  refine ⟨Fintype.card V, Finset.univ, le_rfl, ?_⟩
  intro ⟨v, hv⟩
  simp at hv

theorem matchingSplitNum_le_iff [Finite V] {H : SimpleGraph V} {B : ℕ} :
    matchingSplitNum H ≤ B ↔ HasMatchingSplitLe H B := by
  constructor
  · intro hle
    obtain ⟨S, hScard, hS⟩ := hasMatchingSplitLe_matchingSplitNum H
    exact ⟨S, hScard.trans hle, hS⟩
  · intro hB
    exact Nat.sInf_le hB

theorem Iso.hasMatchingSplitLe_iff {W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') {B : ℕ} :
    HasMatchingSplitLe H B ↔ HasMatchingSplitLe H' B := by
  classical
  constructor
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, by simpa using hcard, ?_⟩
    rintro ⟨v, hv⟩ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h₁ h₂
    have hv' : e.symm v ∉ (S : Set V) := by
      intro hmem
      apply hv
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
      exact ⟨e.symm v, hmem, e.apply_symm_apply v⟩
    have hu₁' : e.symm u₁ ∉ (S : Set V) := by
      intro hmem
      apply hu₁
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
      exact ⟨e.symm u₁, hmem, e.apply_symm_apply u₁⟩
    have hu₂' : e.symm u₂ ∉ (S : Set V) := by
      intro hmem
      apply hu₂
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
      exact ⟨e.symm u₂, hmem, e.apply_symm_apply u₂⟩
    have h1' : (H.induce (S : Set V)ᶜ).Adj ⟨e.symm v, hv'⟩ ⟨e.symm u₁, hu₁'⟩ :=
      e.symm.map_rel_iff.mpr h₁
    have h2' : (H.induce (S : Set V)ᶜ).Adj ⟨e.symm v, hv'⟩ ⟨e.symm u₂, hu₂'⟩ :=
      e.symm.map_rel_iff.mpr h₂
    have heq := congrArg Subtype.val (hS _ _ _ h1' h2')
    exact Subtype.ext (e.symm.injective heq)
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.map e.symm.toEquiv.toEmbedding, by simpa using hcard, ?_⟩
    rintro ⟨v, hv⟩ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h₁ h₂
    have hv' : e v ∉ (S : Set W) := by
      intro hmem
      apply hv
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
      exact ⟨e v, hmem, e.symm_apply_apply v⟩
    have hu₁' : e u₁ ∉ (S : Set W) := by
      intro hmem
      apply hu₁
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
      exact ⟨e u₁, hmem, e.symm_apply_apply u₁⟩
    have hu₂' : e u₂ ∉ (S : Set W) := by
      intro hmem
      apply hu₂
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
      exact ⟨e u₂, hmem, e.symm_apply_apply u₂⟩
    have h1' : (H'.induce (S : Set W)ᶜ).Adj ⟨e v, hv'⟩ ⟨e u₁, hu₁'⟩ :=
      e.map_rel_iff.mpr h₁
    have h2' : (H'.induce (S : Set W)ᶜ).Adj ⟨e v, hv'⟩ ⟨e u₂, hu₂'⟩ :=
      e.map_rel_iff.mpr h₂
    have heq := congrArg Subtype.val (hS _ _ _ h1' h2')
    exact Subtype.ext (e.injective heq)

theorem Iso.matchingSplitNum_eq {W : Type*}
    {H : SimpleGraph V} {H' : SimpleGraph W} (e : H ≃g H') :
    matchingSplitNum H = matchingSplitNum H' := by
  unfold matchingSplitNum
  congr 1
  ext B
  exact Iso.hasMatchingSplitLe_iff e

end MatchingSplit

/-! ### Graph Classes on `Cslib.Complexity.Graph` -/

section GraphClasses

/-- A graph class is a set of finite graphs closed under isomorphism of their induced graphs. -/
@[expose]
def IsGraphClass (ℋ : Set Graph) : Prop :=
  ∀ ⦃H₁ H₂ : Graph⦄, Nonempty (H₁.induced ≃g H₂.induced) → (H₁ ∈ ℋ ↔ H₂ ∈ ℋ)

/-- A finite simple graph `G` belongs to the class `ℋ` (up to isomorphism). -/
@[expose]
def InGraphClass (ℋ : Set Graph) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H ∈ ℋ, Nonempty (H.induced ≃g G)

/-- A graph class `ℋ` is *hereditary* if it is closed under vertex removal (induced subgraphs). -/
@[expose]
def IsHereditary (ℋ : Set Graph) : Prop :=
  IsGraphClass ℋ ∧
    ∀ ⦃H : Graph⦄, H ∈ ℋ → ∀ S : Set {v // v ∈ H.vertices}, InGraphClass ℋ (H.induced.induce S)

/-- A graph class `ℋ` is *matching splittable* if the matching-split number is bounded on `ℋ`. -/
@[expose]
def IsMatchingSplittable (ℋ : Set Graph) : Prop :=
  ∃ B : ℕ, ∀ H ∈ ℋ, HasMatchingSplitLe H.induced B

/-- A class of trees is a graph class whose members are all finite trees. -/
@[expose]
def IsTreeClass (𝒯 : Set Graph) : Prop :=
  IsGraphClass 𝒯 ∧ ∀ T ∈ 𝒯, T.induced.IsTree

/-- A graph class `ℋ` has bounded treewidth if there is a uniform upper bound `B` on
`H.induced.treewidth` for all `H ∈ ℋ`. -/
@[expose]
def HasBoundedTreewidth (ℋ : Set Graph) : Prop :=
  ∃ B : ℕ, ∀ H ∈ ℋ, H.induced.treewidth ≤ B

/-- A graph class `ℋ` has unbounded treewidth if it does not have bounded treewidth. -/
@[expose]
def HasUnboundedTreewidth (ℋ : Set Graph) : Prop :=
  ¬HasBoundedTreewidth ℋ

/-- A graph class `ℋ` is *recursively enumerable* if either it is empty or it is the range of
a computable enumeration `ℕ → Graph` (in the multi-tape Turing machine model). -/
@[expose]
def IsRecursivelyEnumerable (ℋ : Set Graph) : Prop :=
  ℋ = ∅ ∨ ∃ enum : ℕ → Graph, IsComputable enum encUnary encGraph ∧ Set.range enum = ℋ

/-- Canonical graph size `|V(G)| + |E(G)|` on `Cslib.Complexity.Graph` (without duplicates). -/
@[expose]
def graphSize (G : Graph) : ℕ :=
  G.distinctVertices.length + G.edgeList.length

/-- Number of distinct vertices `|V(G)|` of a `Cslib.Complexity.Graph`. -/
@[expose]
def graphNumVerts (G : Graph) : ℕ :=
  G.distinctVertices.length

end GraphClasses

/-! ### $Q$-Coloured Graphs, Colour-Preserving Homomorphisms, and Edge-Colourful Subgraphs -/

section QColoured

universe u v w

variable {V : Type u} {W : Type v} {U : Type w}

/-- A *$Q$-coloured graph* is a pair `(G, c)` consisting of a simple graph `G` and a graph
homomorphism `c : G →g Q` (Section 2.1). -/
@[ext]
structure QColouredGraph {V : Type u} (Q : SimpleGraph V) (W : Type v) where
  /-- The underlying graph. -/
  graph : SimpleGraph W
  /-- The $Q$-colouring homomorphism `G →g Q`. -/
  col : graph →g Q

/-- The canonical $Q$-colouring `(Q, id_Q)` of `Q` by itself. -/
@[expose]
def QColouredGraph.id (Q : SimpleGraph V) : QColouredGraph Q V where
  graph := Q
  col := SimpleGraph.Hom.id

/-- A $Q$-coloured graph `(G, c)` is *surjectively* $Q$-coloured if `c` is surjective on
vertices. -/
@[expose]
def QColouredGraph.IsSurjective {Q : SimpleGraph V} (G : QColouredGraph Q W) : Prop :=
  Function.Surjective G.col

/-- Definition 1 (`def:cE`): A $Q$-colouring `c : G →g Q` induces an edge colouring
`c_E : E(G) → E(Q)` mapping `{u, v}` to `{c u, c v}`. -/
@[expose]
def inducedEdgeCol {Q : SimpleGraph V} (G : QColouredGraph Q W) :
    G.graph.edgeSet → Q.edgeSet :=
  fun e => ⟨Sym2.map G.col e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact G.col.map_rel he⟩

/-- A *colour-preserving homomorphism* from `(H, c_H)` to `(G, c_G)` is a graph homomorphism
`φ : H →g G` satisfying `c_G (φ v) = c_H v` for all `v`. -/
@[ext]
structure ColHom {Q : SimpleGraph V} (H : QColouredGraph Q W) (G : QColouredGraph Q U) where
  /-- The underlying graph homomorphism. -/
  toHom : H.graph →g G.graph
  /-- Colour preservation. -/
  col_comp : ∀ v, G.col (toHom v) = H.col v

/-- The number of colour-preserving homomorphisms `#Hom((H, c_H) → (G, c_G))`. -/
@[expose]
noncomputable def colHomCount {Q : SimpleGraph V}
    (H : QColouredGraph Q W) (G : QColouredGraph Q U) : ℕ :=
  Nat.card (ColHom H G)

/-- A *colour-preserving embedding* is an injective colour-preserving homomorphism. -/
@[ext]
structure ColEmb {Q : SimpleGraph V} (H : QColouredGraph Q W) (G : QColouredGraph Q U)
    extends ColHom H G where
  /-- Injectivity on vertices. -/
  injective : Function.Injective toHom

/-- The number of colour-preserving embeddings `#Emb((H, c_H) → (G, c_G))`. -/
@[expose]
noncomputable def colEmbCount {Q : SimpleGraph V}
    (H : QColouredGraph Q W) (G : QColouredGraph Q U) : ℕ :=
  Nat.card (ColEmb H G)

/-- Edge-colourful subgraphs (`ColSub(H → (G, γ))`): subgraphs `S` of `G` isomorphic to `H` such
that `γ` restricts to a bijection between `E(S)` and the colour set `C`. -/
@[expose]
def ColSub {C : Type*} (H : SimpleGraph V) (G : SimpleGraph W)
    (γ : G.edgeSet → C) : Set G.Subgraph :=
  {S : G.Subgraph | Nonempty (S.coe ≃g H) ∧
    Function.Bijective (fun e : S.edgeSet => γ ⟨e.1, S.edgeSet_subset e.2⟩)}

/-- The number of edge-colourful subgraphs `#ColSub(H → (G, γ))`. -/
@[expose]
noncomputable def colSubCount {C : Type*} (H : SimpleGraph V) (G : SimpleGraph W)
    (γ : G.edgeSet → C) : ℕ :=
  Nat.card (ColSub H G γ)

end QColoured

/-! ### Fractures and Fractured Graphs (Section 2.2) -/

section Fractures

universe u

variable {V : Type u}

/-- The type of edges of `Q` incident to a vertex `v` (`E_Q(v)`). -/
abbrev IncidentEdge (Q : SimpleGraph V) (v : V) : Type u :=
  {e : Q.edgeSet // v ∈ (e.1 : Sym2 V)}

/-- Definition 2 (`def:fracGeneral`): A *fracture* of `Q` is a tuple `ρ = (ρ_v)_{v ∈ V(Q)}`
giving a partition (represented as a `Setoid`) of the incident edge set `E_Q(v)` for each vertex
`v` of `Q`. -/
@[ext]
structure Fracture (Q : SimpleGraph V) where
  /-- The partition of `E_Q(v)` as an equivalence relation on incident edges. -/
  rel : (v : V) → Setoid (IncidentEdge Q v)

/-- Lattice order on fractures: `ρ ≤ σ` iff `ρ` refines `σ` at every vertex. -/
instance instPartialOrderFracture (Q : SimpleGraph V) : PartialOrder (Fracture Q) where
  le ρ σ := ∀ v, ρ.rel v ≤ σ.rel v
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ v _ _ h := h₂ v (h₁ v h)
  le_antisymm _ _ h₁ h₂ := Fracture.ext (funext fun v => le_antisymm (h₁ v) (h₂ v))

/-- The coarsest fracture `⊤` of `Q`, where each `E_Q(v)` forms a single block. -/
@[expose]
def Fracture.top (Q : SimpleGraph V) : Fracture Q where
  rel _ := ⊤

/-- The finest fracture `⊥` of `Q`, where every incident edge is in its own singleton block. -/
@[expose]
def Fracture.bot (Q : SimpleGraph V) : Fracture Q where
  rel _ := ⊥

theorem Fracture.le_top {Q : SimpleGraph V} (ρ : Fracture Q) : ρ ≤ Fracture.top Q :=
  fun _ _ _ _ => trivial

theorem Fracture.bot_le {Q : SimpleGraph V} (ρ : Fracture Q) : Fracture.bot Q ≤ ρ :=
  fun v _ _ h => h ▸ (ρ.rel v).refl _

/-- Vertices of the fractured graph `Q ♯ ρ`: pairs `⟨v, B⟩` where `v ∈ V(Q)` and `B` is a block
of the partition `ρ_v` of `E_Q(v)` (Definition 3, `def:mrhoGeneral`). -/
abbrev FractureVert (Q : SimpleGraph V) (ρ : Fracture Q) : Type u :=
  Σ v : V, Quotient (ρ.rel v)

/-- The incident-edge element at `u` associated to an adjacency `h : Q.Adj u v`. -/
@[expose]
def incidentEdgeOfAdj {Q : SimpleGraph V} {u v : V} (h : Q.Adj u v) : IncidentEdge Q u :=
  ⟨⟨s(u, v), h⟩, Sym2.mem_mk_left u v⟩

/-- Definition 3 (`def:mrhoGeneral`): The *fractured graph* `Q ♯ ρ`. Two block-vertices
`⟨u, b₁⟩` and `⟨v, b₂⟩` are adjacent iff `{u, v} ∈ E(Q)` and `b₁`, `b₂` are the blocks of
`ρ_u`, `ρ_v` containing `{u, v}`. -/
@[expose]
def fractureGraph (Q : SimpleGraph V) (ρ : Fracture Q) : SimpleGraph (FractureVert Q ρ) where
  Adj x y := ∃ h : Q.Adj x.1 y.1,
    x.2 = Quotient.mk (ρ.rel x.1) (incidentEdgeOfAdj h) ∧
    y.2 = Quotient.mk (ρ.rel y.1) (incidentEdgeOfAdj h.symm)
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, by simpa [incidentEdgeOfAdj] using hx⟩⟩
  loopless := ⟨fun x ⟨h, _, _⟩ => Q.loopless.irrefl x.1 h⟩

/-- Definition 4 (`def:fracture_Q_cols`): The *canonical $Q$-colouring* `c_ρ` of `Q ♯ ρ`,
mapping each block-vertex `v^B` to `v`. -/
@[expose]
def canonicalCol (Q : SimpleGraph V) (ρ : Fracture Q) :
    QColouredGraph Q (FractureVert Q ρ) where
  graph := fractureGraph Q ρ
  col :=
    { toFun := Sigma.fst
      map_rel' := by
        rintro x y ⟨h, -, -⟩
        exact h }

/-- The number of blocks `|ρ_v|` in the partition `ρ_v` of `E_Q(v)`. -/
@[expose]
noncomputable def Fracture.numBlocks {Q : SimpleGraph V} (ρ : Fracture Q) (v : V) : ℕ :=
  Nat.card (Quotient (ρ.rel v))

/-- The Möbius weight `∏_{v ∈ V(Q)} (-1)^{|ρ_v|-1} (|ρ_v|-1)!` of a fracture `ρ` relative to `⊤`,
with isolated vertices (`|ρ_v| = 0`) contributing `1`. -/
@[expose]
noncomputable def Fracture.mobiusTop [Fintype V] {Q : SimpleGraph V} (ρ : Fracture Q) : ℤ :=
  ∏ v : V, if ρ.numBlocks v = 0 then 1
    else (-1 : ℤ) ^ (ρ.numBlocks v - 1) * ((ρ.numBlocks v - 1).factorial : ℤ)

end Fractures

/-! ### Computational Problems, Parameterised Turing Reductions, and `⊕W[1]` (Section 2.3) -/

section ComplexityDefs

/-- An instance `(pattern, host)` of subgraph counting modulo 2. -/
@[ext]
structure SubInstance where
  /-- The pattern graph `H`. -/
  pattern : Graph
  /-- The host graph `G`. -/
  host : Graph
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SubInstance`. -/
enc_structure encSubInstance : SubInstance where
  pattern : encGraph,
  host : encGraph

attribute [local fun_prop] encSubInstance_pattern_polyTime
  encSubInstance_host_polyTime encSubInstance_mk_polyTime

/-- Instances of `⊕Sub(ℋ)` restricted to patterns `H ∈ ℋ`. -/
abbrev SubInstanceOn (ℋ : Set Graph) := {x : SubInstance // x.pattern ∈ ℋ}

/-- Encoding of `SubInstanceOn ℋ` via the underlying `SubInstance`. -/
@[expose]
def encSubInstanceOn (ℋ : Set Graph) : SubInstanceOn ℋ ↪ List Bool :=
  ⟨fun x => encSubInstance x.1, fun _ _ h => Subtype.ext (encSubInstance.injective h)⟩

/-- Parameter `|H|` for `⊕Sub(ℋ)`. -/
@[expose]
def paramSub (ℋ : Set Graph) (x : SubInstanceOn ℋ) : ℕ :=
  graphSize x.1.pattern

/-- An instance `(pattern, host, col)` of `⊕cp-Hom`, where `col` maps each declared vertex of
`host` (by position in `host.vertices`) to a vertex label of `pattern`. -/
@[ext]
structure CpHomInstance where
  /-- The pattern graph `H`. -/
  pattern : Graph
  /-- The host graph `G`. -/
  host : Graph
  /-- Vertex colouring function encoded as a list parallel to `host.vertices`. -/
  colList : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `CpHomInstance`. -/
enc_structure encCpHomInstance : CpHomInstance where
  pattern : encGraph,
  host : encGraph,
  colList : (encList encNat)

attribute [local fun_prop] encCpHomInstance_pattern_polyTime
  encCpHomInstance_host_polyTime encCpHomInstance_colList_polyTime encCpHomInstance_mk_polyTime

/-- The vertex-colour lookup on `G.vertices` induced by `colList`. -/
@[expose]
def lookupCol (G : Graph) (colList : List ℕ) (v : ℕ) : ℕ :=
  colList.getD (G.vertices.idxOf v) 0

/-- Predicate stating that `colList` defines a valid surjective `H`-colouring of `G`. -/
@[expose]
def CpHomInstance.IsValidSurjective (x : CpHomInstance) : Prop :=
  (∀ v ∈ x.host.vertices, lookupCol x.host x.colList v ∈ x.pattern.vertices) ∧
  (∀ u v, u ∈ x.host.vertices → v ∈ x.host.vertices → x.host.toSimpleGraph.Adj u v →
    x.pattern.toSimpleGraph.Adj (lookupCol x.host x.colList u) (lookupCol x.host x.colList v)) ∧
  (∀ w ∈ x.pattern.vertices, ∃ v ∈ x.host.vertices, lookupCol x.host x.colList v = w)

/-- Convert a valid `CpHomInstance` to a `QColouredGraph` over `x.pattern.induced`. -/
@[expose]
def CpHomInstance.toQColoured (x : CpHomInstance) (hx : x.IsValidSurjective) :
    QColouredGraph x.pattern.induced {v // v ∈ x.host.vertices} where
  graph := x.host.induced
  col :=
    { toFun := fun v => ⟨lookupCol x.host x.colList v.1, hx.1 v.1 v.2⟩
      map_rel' := fun {u v} huv => hx.2.1 u.1 v.1 u.2 v.2 huv }

/-- Instances of `⊕cp-Hom(ℋ)` restricted to patterns `H ∈ ℋ` and surjectively `H`-coloured
host graphs. -/
abbrev CpHomInstanceOn (ℋ : Set Graph) :=
  {x : CpHomInstance // x.pattern ∈ ℋ ∧ x.IsValidSurjective}

/-- Encoding of `CpHomInstanceOn ℋ`. -/
@[expose]
def encCpHomInstanceOn (ℋ : Set Graph) : CpHomInstanceOn ℋ ↪ List Bool :=
  ⟨fun x => encCpHomInstance x.1, fun _ _ h => Subtype.ext (encCpHomInstance.injective h)⟩

/-- Parameter `|H|` for `⊕cp-Hom(ℋ)`. -/
@[expose]
def paramCpHom (ℋ : Set Graph) (x : CpHomInstanceOn ℋ) : ℕ :=
  graphSize x.1.pattern

/-- Definition of `⊕Clique` (Section 2.3): given `(G, k)`, decide whether the number of
`k`-cliques in `G` is odd. -/
@[expose]
def ParityClique : Set CliqueInstance :=
  {x | Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)}

/-- Definition 7 (`⊕Sub(ℋ)`): given `H ∈ ℋ` and `G`, decide whether `#Sub(H → G)` is odd. -/
@[expose]
def ParitySub (ℋ : Set Graph) : Set (SubInstanceOn ℋ) :=
  {x | Odd (subgraphCount x.1.pattern.induced x.1.host.induced)}

/-- Definition 6 (`⊕cp-Hom(ℋ)`): given `H ∈ ℋ` and surjectively `H`-coloured `(G, c)`, decide
whether `#Hom((H, id_H) → (G, c))` is odd. -/
@[expose]
def ParityCpHom (ℋ : Set Graph) : Set (CpHomInstanceOn ℋ) :=
  {x | Odd (colHomCount (QColouredGraph.id x.1.pattern.induced) (x.1.toQColoured x.2.2))}

/-- **Parameterised Turing reduction** `(A, κA) ≤^{fpt}_T (B, κB)` (Section 2.3):
a deterministic oracle program `prog : α × ℕ → WordQueryComp Unit Bool` running in polynomial time
in `|encA a| + pad` (`IsOraclePPTOn`), paired with computable functions `f, g : ℕ → ℕ`, such that
for every padding budget `pad ≥ f (κA a)`:
1. running `prog (a, pad)` against `languageOracle (encB '' B)` decides `a ∈ A`;
2. every query word made during the run encodes an instance `b : β` with `κB b ≤ g (κA a)`. -/
@[expose]
def FPTTuringReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) : Prop :=
  ∃ (prog : α × ℕ → WordQueryComp Unit Bool) (f g : ℕ → ℕ),
    IsComputable f encNat encNat ∧
    IsComputable g encNat encNat ∧
    IsOraclePPTOn (encPair encA encUnary) encBool
      (fun p => OracleComp.interpret ProbOracleComp.query (prog p)) ∧
    (∀ a : α, ∀ pad : ℕ, f (κA a) ≤ pad →
      OracleComp.interpret (m := Id) (languageOracle (encB '' B)) (prog (a, pad)) =
        @decide (a ∈ A) (Classical.propDecidable _)) ∧
    (∀ a : α, ∀ pad : ℕ, f (κA a) ≤ pad →
      ∀ q ∈ OracleComp.queriesWith (languageOracle (encB '' B)) (prog (a, pad)),
        ∃ b : β, encB b = q.2 ∧ κB b ≤ g (κA a))

/-- A parameterised problem `(B, κB)` is **`⊕W[1]`-hard** if `⊕Clique ≤^{fpt}_T (B, κB)`. -/
@[expose]
def ParityW1Hard {β : Type} (encB : β ↪ List Bool) (κB : β → ℕ) (B : Set β) : Prop :=
  FPTTuringReducible encCliqueInstance encB CliqueInstance.m κB ParityClique B

/-- A parameterised problem `(B, κB)` is **`⊕W[1]`-complete** if it is `⊕W[1]`-hard and
`(B, κB) ≤^{fpt}_T ⊕Clique`. -/
@[expose]
def ParityW1Complete {β : Type} (encB : β ↪ List Bool) (κB : β → ℕ) (B : Set β) : Prop :=
  ParityW1Hard encB κB B ∧
  FPTTuringReducible encB encCliqueInstance κB CliqueInstance.m B ParityClique

/-- Fine-grained time solvability in time `f(κ a) * |host a|^{ε * μ a}` for a given exponent
measure `μ` and parameter `κ` and host-size measure `hostSize`. -/
@[expose]
def SolvableInSubPolyExpTime {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (κ μ hostSize : α → ℕ) : Prop :=
  ∃ (f : ℕ → ℕ), ∀ ε : ℝ, 0 < ε →
    DecidableInTimeO A enc fun a =>
      (f (κ a) : ℝ) * ((hostSize a + 2 : ℕ) : ℝ) ^ (ε * (μ a : ℝ))

/-- Fine-grained time solvability in time `f(κ a) * |host a|^{o(μ a / log μ a)}`. -/
@[expose]
def SolvableInSubLogExpTime {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (κ μ hostSize : α → ℕ) : Prop :=
  ∃ (f : ℕ → ℕ), ∀ ε : ℝ, 0 < ε →
    DecidableInTimeO A enc fun a =>
      (f (κ a) : ℝ) *
        ((hostSize a + 2 : ℕ) : ℝ) ^
          (ε * ((μ a : ℝ) / max 1 (Real.log (μ a : ℝ))))

/-- Canonical `rETH` from `CslibFrontier` (`Cslib.Complexity.rETH`). -/
abbrev rETH : Prop := Cslib.Complexity.rETH

end ComplexityDefs

section PublicAPI

theorem subgraphCount_def {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) :
    subgraphCount H G = Nat.card {S : G.Subgraph // Nonempty (S.coe ≃g H)} := rfl

theorem graphSize_def (G : Graph) :
    graphSize G = G.distinctVertices.length + G.edgeList.length := rfl

theorem graphSize_eq_fun :
    graphSize = fun G => G.distinctVertices.length + G.edgeList.length := rfl

theorem inducedEdgeCol_def {V W : Type*} {Q : SimpleGraph V} (G : QColouredGraph Q W)
    (e : G.graph.edgeSet) : (inducedEdgeCol G e).1 = Sym2.map G.col e.1 := rfl

theorem colHomCount_def {V W U : Type*} {Q : SimpleGraph V}
    (H : QColouredGraph Q W) (G : QColouredGraph Q U) :
    colHomCount H G = Nat.card (ColHom H G) := rfl

theorem colEmbCount_def {V W U : Type*} {Q : SimpleGraph V}
    (H : QColouredGraph Q W) (G : QColouredGraph Q U) :
    colEmbCount H G = Nat.card (ColEmb H G) := rfl

theorem colSubCount_def {V W C : Type*} (H : SimpleGraph V) (G : SimpleGraph W)
    (γ : G.edgeSet → C) : colSubCount H G γ = Nat.card (ColSub H G γ) := rfl

theorem Fracture.top_def {V : Type*} (Q : SimpleGraph V) (v : V) :
    (Fracture.top Q).rel v = ⊤ := rfl

theorem incidentEdgeOfAdj_def {V : Type*} {Q : SimpleGraph V} {u v : V} (h : Q.Adj u v) :
    incidentEdgeOfAdj h = ⟨⟨s(u, v), h⟩, Sym2.mem_mk_left u v⟩ := rfl

theorem fractureGraph_def {V : Type*} (Q : SimpleGraph V) (ρ : Fracture Q)
    (x y : FractureVert Q ρ) :
    (fractureGraph Q ρ).Adj x y =
      (∃ h : Q.Adj x.1 y.1,
        x.2 = Quotient.mk (ρ.rel x.1) (incidentEdgeOfAdj h) ∧
        y.2 = Quotient.mk (ρ.rel y.1) (incidentEdgeOfAdj h.symm)) := rfl

theorem Fracture.numBlocks_def {V : Type*} {Q : SimpleGraph V} (ρ : Fracture Q) (v : V) :
    ρ.numBlocks v = Nat.card (Quotient (ρ.rel v)) := rfl

theorem Fracture.mobiusTop_def {V : Type*} [Fintype V] {Q : SimpleGraph V} (ρ : Fracture Q) :
    ρ.mobiusTop = ∏ v : V, if ρ.numBlocks v = 0 then 1
      else (-1 : ℤ) ^ (ρ.numBlocks v - 1) * ((ρ.numBlocks v - 1).factorial : ℤ) := rfl

theorem paramSub_def (ℋ : Set Graph) (x : SubInstanceOn ℋ) :
    paramSub ℋ x = graphSize x.1.pattern := rfl

theorem lookupCol_def (G : Graph) (colList : List ℕ) (v : ℕ) :
    lookupCol G colList v = colList.getD (G.vertices.idxOf v) 0 := rfl

theorem CpHomInstance.toQColoured_graph (x : CpHomInstance) (hx : x.IsValidSurjective) :
    (x.toQColoured hx).graph = x.host.induced := rfl

theorem CpHomInstance.toQColoured_col (x : CpHomInstance) (hx : x.IsValidSurjective)
    (v : {u // u ∈ x.host.vertices}) :
    (x.toQColoured hx).col v = ⟨lookupCol x.host x.colList v.1, hx.1 v.1 v.2⟩ := rfl

theorem paramCpHom_def (ℋ : Set Graph) (x : CpHomInstanceOn ℋ) :
    paramCpHom ℋ x = graphSize x.1.pattern := rfl

theorem ParityClique_def :
    ParityClique = {x : CliqueInstance |
      Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)} := rfl

end PublicAPI

end Papers.arxiv_2301_01696
