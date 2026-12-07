module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.TwoCoreExt
public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.LabeledTree.RootedForest

/-!
# Core Definitions for Structural Parameterizations of Biclique-Free Vertex Deletion

This module defines the combinatorial objects, reduction-rule primitives, structural graph
parameters, and Turing-machine problem encodings for Lito Goldmann, Leon Kellerhals, and Tomohiro
Koana, *"Structural Parameterizations of the Biclique-Free Vertex Deletion Problem"*
(`arXiv:2308.00501v1`).

## Main definitions

* `Papers.«arxiv-2308.00501».IsBiclique`, `HasBiclique`, `IsBicliqueFree`: bicliques $K_{i,j}$
  (not necessarily induced) in a `SimpleGraph`.
* `Papers.«arxiv-2308.00501».IsBFVDSolution`, `HasBFVDSolution`: solutions to **Biclique-Free
  Vertex Deletion** (\textsc{BFVD}).
* `Papers.«arxiv-2308.00501».IsBDDSolution`, `HasBDDSolution`: solutions to **Bounded-Degree
  Deletion** (\textsc{BDD}).
* `Papers.«arxiv-2308.00501».IsWBDDSolution`, `HasWBDDSolution`: solutions to **Weighted
  Bounded-Degree Deletion** (\textsc{WBDD}).
* `Papers.«arxiv-2308.00501».smallerSides`, `smallerSideUnion`, `sside`, `bicliqueCore`:
  smaller-side families $\mathcal{S}_G$, union $\bigcup_{S \in \mathcal{S}_G} S$, cardinality
  $\mathsf{ss}(G)$, and the subgraph obtained by exhaustive application of Rule 1 (`main.tex:411`).
* `Papers.«arxiv-2308.00501».IsOptionForestAncestor`, `ReachesRootIn`:
  `Option`-parent treedepth helpers bridging to `PaperLib`'s `SimpleGraph.treedepth`.
* `Papers.«arxiv-2308.00501».BFVDInstance`, `BFVD`, `BFVDPosK`, `BFVDFixed`, `BFVDGe2`,
  `BDDInstance`, `BDD`, `WBDDInstance`, `WBDD`, `WBDDFixed`: encoded decision problems on
  `Cslib.Complexity.Graph` together with structural graph parameters (`graphVC`,
  `graphDegeneracy`, `graphFVN`, `graphFEN`, `graphTD`).

## Main results

* `Papers.«arxiv-2308.00501».hasBDDSolution_iff_hasBFVDSolution`: equivalence between
  \textsc{BDD}$(G, r, k)$ and \textsc{BFVD}$(G, 1, r + 1, k)$ (Section 1).
* `Papers.«arxiv-2308.00501».hasBDDSolution_zero_iff_vertexCover`: equivalence between
  \textsc{BDD}$(G, 0, k)$ and \textsc{Vertex Cover} (Section 1).
* `Papers.«arxiv-2308.00501».isBicliqueFree_of_degeneracy_lt`: a $d$-degenerate graph contains no
  $K_{i,j}$ with $d < i \le j$.
* `Papers.«arxiv-2308.00501».isBicliqueFree_of_isAcyclic`: an acyclic graph contains no $K_{i,j}$
  with $2 \le i \le j$.
* `Papers.«arxiv-2308.00501».degeneracy_le_vertexCoverNum`,
  `degeneracy_le_feedbackVertexNum_add_one`: parameter inequalities $d(G) \le \mathrm{vc}(G)$ and
  $d(G) \le \mathrm{fvn}(G) + 1$.
* `Papers.«arxiv-2308.00501».rule1_hasBFVDSolution_iff`: correctness of Rule 1 (`main.tex:411`).
* `Papers.«arxiv-2308.00501».lemma_s_is_vc`: Lemma 1 (`main.tex:427–431`): after exhaustive
  application of Rule 1, $\bigcup_{S \in \mathcal{S}_G} S$ is a vertex cover of $G$.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM

section Combinatorial

variable {V W : Type*}

/-- A pair `(S, T)` of disjoint finite vertex sets forms a (not necessarily induced) biclique
`K_{i, j}` in `G` if `S.card = i`, `T.card = j`, and every vertex in `S` is adjacent to every
vertex in `T`. -/
def IsBiclique (G : SimpleGraph V) (i j : ℕ) (S T : Finset V) : Prop :=
  Disjoint S T ∧ S.card = i ∧ T.card = j ∧ ∀ s ∈ S, ∀ t ∈ T, G.Adj s t

/-- A graph `G` contains a biclique `K_{i, j}` as a (not necessarily induced) subgraph. -/
def HasBiclique (G : SimpleGraph V) (i j : ℕ) : Prop :=
  ∃ S T : Finset V, IsBiclique G i j S T

/-- A graph `G` is `K_{i, j}`-free if it contains no biclique `K_{i, j}`. -/
def IsBicliqueFree (G : SimpleGraph V) (i j : ℕ) : Prop :=
  ¬ HasBiclique G i j

/-- A finite vertex set `D` is a **Biclique-Free Vertex Deletion** (\textsc{BFVD}) solution for
`(G, i, j, k)` if `D.card ≤ k` and `G - D` contains no `K_{i, j}`. -/
def IsBFVDSolution (G : SimpleGraph V) (i j k : ℕ) (D : Finset V) : Prop :=
  D.card ≤ k ∧ IsBicliqueFree (G.induce (Dᶜ : Set V)) i j

/-- There exists a \textsc{BFVD} solution of size at most `k` for `(G, i, j)`. -/
def HasBFVDSolution (G : SimpleGraph V) (i j k : ℕ) : Prop :=
  ∃ D : Finset V, IsBFVDSolution G i j k D

/-- A finite vertex set `D` is a **Bounded-Degree Deletion** (\textsc{BDD}) solution for
`(G, r, k)` if `D.card ≤ k` and every remaining vertex `v ∉ D` has at most `r` neighbors outside
`D`. -/
def IsBDDSolution (G : SimpleGraph V) (r k : ℕ) (D : Finset V) : Prop :=
  D.card ≤ k ∧ ∀ v : V, v ∉ D → (G.neighborSet v \ (D : Set V)).encard ≤ r

/-- There exists a \textsc{BDD} solution of size at most `k` for `(G, r)`. -/
def HasBDDSolution (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ D : Finset V, IsBDDSolution G r k D

/-- A finite vertex set `D` is a **Weighted Bounded-Degree Deletion** (\textsc{WBDD}) solution for
`(G, r, k, w)` if `D.card ≤ k` and every remaining vertex `v ∉ D` satisfies
`deg_{G - D}(v) + w v ≤ r` (stated in `ℕ∞` without truncated subtraction). -/
def IsWBDDSolution (G : SimpleGraph V) (r k : ℕ) (w : V → ℕ) (D : Finset V) : Prop :=
  D.card ≤ k ∧ ∀ v : V, v ∉ D → (G.neighborSet v \ (D : Set V)).encard + (w v : ℕ∞) ≤ r

/-- There exists a \textsc{WBDD} solution of size at most `k` for `(G, r, w)`. -/
def HasWBDDSolution (G : SimpleGraph V) (r k : ℕ) (w : V → ℕ) : Prop :=
  ∃ D : Finset V, IsWBDDSolution G r k w D

/-- The family $\mathcal{S}_G$ of smaller sides of all bicliques `K_{i, j}` in `G`. -/
def smallerSides (G : SimpleGraph V) (i j : ℕ) : Set (Finset V) :=
  { S : Finset V | ∃ T : Finset V, IsBiclique G i j S T }

/-- The union $\bigcup_{S \in \mathcal{S}_G} S$ of all smaller sides of bicliques `K_{i, j}`
in `G`. -/
def smallerSideUnion (G : SimpleGraph V) (i j : ℕ) : Set V :=
  ⋃ S ∈ smallerSides G i j, (S : Set V)

/-- The parameter $\mathsf{ss}(G) = \lvert \bigcup_{S \in \mathcal{S}_G} S \rvert$. -/
noncomputable def sside (G : SimpleGraph V) (i j : ℕ) : ℕ :=
  (smallerSideUnion G i j).ncard

/-- A vertex `v` belongs to some biclique `K_{i, j}` in `G`. -/
def PartOfBicliqueVert (G : SimpleGraph V) (i j : ℕ) (v : V) : Prop :=
  ∃ S T : Finset V, IsBiclique G i j S T ∧ (v ∈ S ∨ v ∈ T)

/-- An edge `u ~ v` of `G` belongs to some biclique `K_{i, j}` in `G` (connecting the two sides). -/
def PartOfBicliqueEdge (G : SimpleGraph V) (i j : ℕ) (u v : V) : Prop :=
  ∃ S T : Finset V, IsBiclique G i j S T ∧ ((u ∈ S ∧ v ∈ T) ∨ (v ∈ S ∧ u ∈ T))

/-- The spanning subgraph of `G` retaining precisely those edges that belong to at least one
biclique `K_{i, j}` (exhaustive Rule 1 on edges). -/
def bicliqueCore (G : SimpleGraph V) (i j : ℕ) : SimpleGraph V where
  Adj u v := PartOfBicliqueEdge G i j u v
  symm := ⟨fun _ _ h => by
    obtain ⟨S, T, hST, h | h⟩ := h
    · exact ⟨S, T, hST, Or.inr h⟩
    · exact ⟨S, T, hST, Or.inl h⟩⟩
  loopless := ⟨fun v h => by
    obtain ⟨S, T, hST, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exact (hST.2.2.2 v h1 v h2).ne rfl
    · exact (hST.2.2.2 v h1 v h2).ne rfl⟩

/-- The induced subgraph of `bicliqueCore G i j` on vertices belonging to at least one biclique
`K_{i, j}` (exhaustive Rule 1 on both vertices and edges). -/
def bicliqueCoreInduced (G : SimpleGraph V) (i j : ℕ) :
    SimpleGraph { v : V // PartOfBicliqueVert G i j v } :=
  (bicliqueCore G i j).induce { v : V | PartOfBicliqueVert G i j v }

/-- Feedback edge set of `G`: an edge subset `F ⊆ G.edgeSet` whose deletion leaves `G` acyclic
(Section 2, line 348). -/
abbrev IsFeedbackEdgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  SimpleGraph.IsFeedbackEdgeSet G F

/-- The **feedback edge number** $\mathrm{fen}(G)$ of a graph `G`: the minimum cardinality of a
finite feedback edge set of `G` (Section 2, line 349). -/
noncomputable abbrev feedbackEdgeNum (G : SimpleGraph V) : ℕ :=
  SimpleGraph.fesNum G

/-- Ancestor relation in a rooted forest specified by a parent map `parent : V → Option V`:
`IsOptionForestAncestor parent u v` holds if `u` lies on the path from `v` up to a root. -/
def IsOptionForestAncestor (parent : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => parent y = some x) u v

/-- Ancestor relation in a rooted forest specified by a parent map `parent : V → Option V`:
`IsForestAncestor parent u v` holds if `u` lies on the path from `v` up to a root. -/
abbrev IsForestAncestor (parent : V → Option V) (u v : V) : Prop :=
  IsOptionForestAncestor parent u v

/-- Every vertex reaches a root (`parent r = none`) in at most `d` vertices along `parent`
(a rooted forest of depth at most `d`, Section 2, lines 360–364). -/
def ReachesRootIn (parent : V → Option V) : ℕ → V → Prop
  | 0, _ => False
  | d + 1, v => parent v = none ∨ ∃ p, parent v = some p ∧ ReachesRootIn parent d p

/-- `G` has treedepth at most `d` if `G` embeds into the ancestor-descendant closure of a rooted
forest on `V` of depth at most `d` (Section 2, lines 360–364). -/
def HasTreedepthLe (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ parent : V → Option V,
    (∀ v : V, ReachesRootIn parent d v) ∧
    (∀ u v : V, G.Adj u v →
      Papers.arxiv_2308_00501.IsForestAncestor parent u v ∨
      Papers.arxiv_2308_00501.IsForestAncestor parent v u)

/-- The **treedepth** $\mathrm{td}(G)$ of a graph `G`: the minimum `d` such that `G` embeds in a
rooted forest of depth `d` (Section 2, line 364). -/
noncomputable def treedepth (G : SimpleGraph V) : ℕ :=
  sInf { d : ℕ | Papers.arxiv_2308_00501.HasTreedepthLe G d }

/-! ### Basic API for bicliques and deletion solutions -/

/-- Lift a `Finset V` whose elements satisfy `p` to a `Finset { v : V // p v }` of the same
cardinality. -/
private def liftFinset {p : V → Prop} (S : Finset V) (hS : ∀ v ∈ S, p v) :
    Finset { v : V // p v } :=
  let f : { v : V // v ∈ S } ↪ { v : V // p v } :=
    ⟨fun x => ⟨x.1, hS x.1 x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (Subtype.mk.inj h)⟩
  S.attach.map f

private lemma card_liftFinset {p : V → Prop} (S : Finset V) (hS : ∀ v ∈ S, p v) :
    (liftFinset S hS).card = S.card := by
  simp [liftFinset]

private lemma mem_liftFinset {p : V → Prop} {S : Finset V} {hS : ∀ v ∈ S, p v}
    {x : { v : V // p v }} : x ∈ liftFinset S hS ↔ x.1 ∈ S := by
  simp only [liftFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hax⟩
    have hval : a = x.1 := congrArg Subtype.val hax
    exact hval ▸ ha
  · intro hx
    exact ⟨x.1, hx, Subtype.eta x x.2⟩

/-- Characterization of `IsBiclique`. -/
theorem isBiclique_iff {G : SimpleGraph V} {i j : ℕ} {S T : Finset V} :
    IsBiclique G i j S T ↔
      Disjoint S T ∧ S.card = i ∧ T.card = j ∧ ∀ s ∈ S, ∀ t ∈ T, G.Adj s t :=
  Iff.rfl

/-- Characterization of `HasBiclique`. -/
theorem hasBiclique_iff {G : SimpleGraph V} {i j : ℕ} :
    HasBiclique G i j ↔ ∃ S T : Finset V, IsBiclique G i j S T :=
  Iff.rfl

/-- Characterization of `IsBicliqueFree`. -/
theorem isBicliqueFree_iff {G : SimpleGraph V} {i j : ℕ} :
    IsBicliqueFree G i j ↔ ¬ HasBiclique G i j :=
  Iff.rfl

/-- Characterization of `IsBFVDSolution`. -/
theorem isBFVDSolution_iff {G : SimpleGraph V} {i j k : ℕ} {D : Finset V} :
    IsBFVDSolution G i j k D ↔ D.card ≤ k ∧ IsBicliqueFree (G.induce (Dᶜ : Set V)) i j :=
  Iff.rfl

/-- Characterization of `HasBFVDSolution`. -/
theorem hasBFVDSolution_iff {G : SimpleGraph V} {i j k : ℕ} :
    HasBFVDSolution G i j k ↔ ∃ D : Finset V, IsBFVDSolution G i j k D :=
  Iff.rfl

/-- Characterization of `IsBDDSolution`. -/
theorem isBDDSolution_iff {G : SimpleGraph V} {r k : ℕ} {D : Finset V} :
    IsBDDSolution G r k D ↔
      D.card ≤ k ∧ ∀ v : V, v ∉ D → (G.neighborSet v \ (D : Set V)).encard ≤ r :=
  Iff.rfl

/-- Characterization of `HasBDDSolution`. -/
theorem hasBDDSolution_iff {G : SimpleGraph V} {r k : ℕ} :
    HasBDDSolution G r k ↔ ∃ D : Finset V, IsBDDSolution G r k D :=
  Iff.rfl

/-- Characterization of `IsWBDDSolution`. -/
theorem isWBDDSolution_iff {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ} {D : Finset V} :
    IsWBDDSolution G r k w D ↔
      D.card ≤ k ∧ ∀ v : V, v ∉ D → (G.neighborSet v \ (D : Set V)).encard + (w v : ℕ∞) ≤ r :=
  Iff.rfl

/-- Characterization of `HasWBDDSolution`. -/
theorem hasWBDDSolution_iff {G : SimpleGraph V} {r k : ℕ} {w : V → ℕ} :
    HasWBDDSolution G r k w ↔ ∃ D : Finset V, IsWBDDSolution G r k w D :=
  Iff.rfl

/-- Membership characterization for `smallerSides`. -/
theorem mem_smallerSides_iff {G : SimpleGraph V} {i j : ℕ} {S : Finset V} :
    S ∈ smallerSides G i j ↔ ∃ T : Finset V, IsBiclique G i j S T :=
  Iff.rfl

/-- Membership characterization for `smallerSideUnion`. -/
theorem mem_smallerSideUnion_iff {G : SimpleGraph V} {i j : ℕ} {v : V} :
    v ∈ smallerSideUnion G i j ↔ ∃ S T : Finset V, IsBiclique G i j S T ∧ v ∈ S := by
  simp [smallerSideUnion, smallerSides]

/-- Cardinality characterization for `sside`. -/
theorem sside_eq (G : SimpleGraph V) (i j : ℕ) :
    sside G i j = (smallerSideUnion G i j).ncard := by
  exact (rfl : (smallerSideUnion G i j).ncard = sside G i j).symm

/-- Characterization of `PartOfBicliqueVert`. -/
theorem partOfBicliqueVert_iff {G : SimpleGraph V} {i j : ℕ} {v : V} :
    PartOfBicliqueVert G i j v ↔ ∃ S T : Finset V, IsBiclique G i j S T ∧ (v ∈ S ∨ v ∈ T) :=
  Iff.rfl

/-- Characterization of `PartOfBicliqueEdge`. -/
theorem partOfBicliqueEdge_iff {G : SimpleGraph V} {i j : ℕ} {u v : V} :
    PartOfBicliqueEdge G i j u v ↔
      ∃ S T : Finset V, IsBiclique G i j S T ∧ ((u ∈ S ∧ v ∈ T) ∨ (v ∈ S ∧ u ∈ T)) :=
  Iff.rfl

/-- Adjacency characterization for `bicliqueCore`. -/
theorem bicliqueCore_adj_iff {G : SimpleGraph V} {i j : ℕ} {u v : V} :
    (bicliqueCore G i j).Adj u v ↔ PartOfBicliqueEdge G i j u v :=
  Iff.rfl

/-- Characterization of `IsFeedbackEdgeSet`. -/
theorem isFeedbackEdgeSet_iff {G : SimpleGraph V} {F : Set (Sym2 V)} :
    Papers.arxiv_2308_00501.IsFeedbackEdgeSet G F ↔
      F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic :=
  SimpleGraph.isFeedbackEdgeSet_iff

/-- Characterization of `feedbackEdgeNum` via `sInf`. -/
theorem feedbackEdgeNum_eq (G : SimpleGraph V) :
    feedbackEdgeNum G = sInf { k : ℕ |
      ∃ F : Finset (Sym2 V),
        Papers.arxiv_2308_00501.IsFeedbackEdgeSet G (F : Set (Sym2 V)) ∧ F.card = k } :=
  SimpleGraph.fesNum_def G

/-- Characterization of `IsOptionForestAncestor`. -/
theorem isOptionForestAncestor_iff {parent : V → Option V} {u v : V} :
    IsOptionForestAncestor parent u v ↔
      Relation.ReflTransGen (fun x y => parent y = some x) u v :=
  Iff.rfl

/-- Characterization of `IsForestAncestor`. -/
theorem isForestAncestor_iff {parent : V → Option V} {u v : V} :
    Papers.arxiv_2308_00501.IsForestAncestor parent u v ↔
      Relation.ReflTransGen (fun x y => parent y = some x) u v :=
  Iff.rfl

/-- Zero-depth base case for `ReachesRootIn`. -/
@[simp]
theorem reachesRootIn_zero_iff {parent : V → Option V} {v : V} :
    ReachesRootIn parent 0 v ↔ False :=
  Iff.rfl

/-- Successor-depth step for `ReachesRootIn`. -/
theorem reachesRootIn_succ_iff {parent : V → Option V} {d : ℕ} {v : V} :
    ReachesRootIn parent (d + 1) v ↔
      parent v = none ∨ ∃ p, parent v = some p ∧ ReachesRootIn parent d p :=
  Iff.rfl

/-- Characterization of `HasTreedepthLe`. -/
theorem hasTreedepthLe_iff {G : SimpleGraph V} {d : ℕ} :
    Papers.arxiv_2308_00501.HasTreedepthLe G d ↔
      ∃ parent : V → Option V,
        (∀ v : V, ReachesRootIn parent d v) ∧
        (∀ u v : V, G.Adj u v →
          Papers.arxiv_2308_00501.IsForestAncestor parent u v ∨
          Papers.arxiv_2308_00501.IsForestAncestor parent v u) :=
  Iff.rfl

/-- Characterization of `treedepth` via `sInf`. -/
theorem treedepth_eq (G : SimpleGraph V) :
    Papers.arxiv_2308_00501.treedepth G =
      sInf { d : ℕ | Papers.arxiv_2308_00501.HasTreedepthLe G d } := by
  exact (rfl : _ = Papers.arxiv_2308_00501.treedepth G).symm

private lemma reachesRootIn_mono_defs {parent : V → Option V} {d₁ d₂ : ℕ} {v : V}
    (h : ReachesRootIn parent d₁ v) (hle : d₁ ≤ d₂) : ReachesRootIn parent d₂ v := by
  induction d₁ generalizing d₂ v with
  | zero => exact h.elim
  | succ k ih =>
    cases d₂ with
    | zero => omega
    | succ d₂' =>
      rcases h with hnone | ⟨p, hp, hrec⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨p, hp, ih hrec (by omega)⟩

/-- Equivalence between `PaperLib`'s `SimpleGraph.HasTreedepthLe` and `Option`-parent treedepth
decompositions. -/
theorem hasTreedepthLe_iff_option [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.HasTreedepthLe d ↔
      ∃ parent : V → Option V,
        (∀ v : V, ReachesRootIn parent d v) ∧
        (∀ u v : V, G.Adj u v →
          IsOptionForestAncestor parent u v ∨ IsOptionForestAncestor parent v u) := by
  classical
  constructor
  · intro h
    rw [SimpleGraph.hasTreedepthLe_iff] at h
    rcases h with ⟨F, roots, hF, hle, hdepth⟩
    let parent : V → Option V := fun v => if v ∈ roots then none else some (hF.forestParent v)
    have hreaches_dist : ∀ (m : ℕ) (v : V),
        F.dist v (hF.rootOf v) = m → ReachesRootIn parent (m + 1) v := by
      intro m
      induction m with
      | zero =>
        intro v hm
        rw [reachesRootIn_succ_iff]
        by_cases hv : v ∈ roots
        · exact Or.inl (by simp [parent, hv])
        · exfalso
          have h1 := hF.dist_forestParent_add_one hv
          rw [hm] at h1
          omega
      | succ m ih =>
        intro v hm
        have hv : v ∉ roots := by
          intro hmem
          have h0 := hF.rootOf_eq_of_mem_roots hmem
          rw [h0, SimpleGraph.dist_self] at hm
          omega
        rw [reachesRootIn_succ_iff]
        refine Or.inr ⟨hF.forestParent v, by simp [parent, hv], ih (hF.forestParent v) ?_⟩
        have hroot : hF.rootOf (hF.forestParent v) = hF.rootOf v :=
          (hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hv)).symm
        have hstep := hF.dist_forestParent_add_one hv
        rw [hroot]
        omega
    have hanc_conv : ∀ (k : ℕ) (u v : V),
        (hF.forestParent)^[k] v = u → IsOptionForestAncestor parent u v := by
      intro k
      induction k with
      | zero =>
        intro u v hk
        change v = u at hk
        subst hk
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro u v hk
        rw [Function.iterate_succ_apply] at hk
        by_cases hv : v ∈ roots
        · rw [hF.forestParent_of_mem_roots hv] at hk
          exact ih u v hk
        · have hsub := ih u (hF.forestParent v) hk
          exact Relation.ReflTransGen.tail hsub (by simp [parent, hv])
    refine ⟨parent, fun v => ?_, fun u v hadj => ?_⟩
    · have hle_d : F.dist v (hF.rootOf v) + 1 ≤ d :=
        (SimpleGraph.dist_rootOf_add_one_le_rootedForestDepth hF v).trans hdepth
      exact reachesRootIn_mono_defs (hreaches_dist _ v rfl) hle_d
    · have hcl := (SimpleGraph.rootedForestClosure_adj hF).mp (hle hadj)
      rcases hcl.2 with h1 | h2
      · obtain ⟨k, hk⟩ := SimpleGraph.isForestAncestor_iff.mp h1
        exact Or.inl (hanc_conv k u v hk)
      · obtain ⟨k, hk⟩ := SimpleGraph.isForestAncestor_iff.mp h2
        exact Or.inr (hanc_conv k v u hk)
  · rintro ⟨parent, hreach, hadj_anc⟩
    let p : Option V → Option V
      | none => none
      | some v => parent v
    have hp_none : ∀ (m : ℕ) (v : V),
        ReachesRootIn parent m v → ∃ k ≤ m, 1 ≤ k ∧ p^[k] (some v) = none := by
      intro m
      induction m with
      | zero => intro v hv; exact hv.elim
      | succ m ih =>
        intro v hv
        rcases hv with hnone | ⟨q, hq, hrec⟩
        · refine ⟨1, by omega, le_rfl, ?_⟩
          simp [p, hnone]
        · obtain ⟨k, hkm, hk1, hpk⟩ := ih q hrec
          refine ⟨k + 1, by omega, by omega, ?_⟩
          rw [Function.iterate_succ_apply]
          simpa [p, hq] using hpk
    have hp_all : ∀ x : Option V, ∃ k, p^[k] x = none := by
      rintro (_ | v)
      · exact ⟨0, rfl⟩
      · obtain ⟨k, _, _, hk⟩ := hp_none d v (hreach v)
        exact ⟨k, hk⟩
    let T := SimpleGraph.graphOfParentMap p
    have hT : T.IsTree := SimpleGraph.isTree_graphOfParentMap (r := none) rfl hp_all
    let F : SimpleGraph V := T.comap Option.some
    let roots : Set V := { r : V | T.Adj none (some r) }
    have hF : F.IsRootedForest roots := SimpleGraph.isRootedForest_of_optionTree hT
    have hmem_roots : ∀ r : V, r ∈ roots ↔ parent r = none := fun r => by
      simp only [roots, Set.mem_ofPred_eq, T, SimpleGraph.graphOfParentMap_adj]
      constructor
      · rintro ⟨_, h | h⟩
        · simp [p] at h
        · simpa [p] using h
      · intro hr
        exact ⟨by simp, Or.inr (by simpa [p] using hr)⟩
    have hF_adj : ∀ u v : V, F.Adj u v ↔ u ≠ v ∧ (parent u = some v ∨ parent v = some u) :=
      fun u v => by
        simp only [F, SimpleGraph.comap_adj, T, SimpleGraph.graphOfParentMap_adj, p]
        exact ⟨fun ⟨hne, h⟩ => ⟨fun huv => hne (congrArg some huv), h⟩,
          fun ⟨hne, h⟩ => ⟨by simpa using hne, h⟩⟩
    let k0 : V → ℕ := fun v => Nat.find (hp_all (some v))
    have hk0_spec : ∀ v : V, p^[k0 v] (some v) = none := fun v => Nat.find_spec (hp_all (some v))
    have hk0_pos : ∀ v : V, 1 ≤ k0 v := fun v => by
      by_contra hlt
      have hk : k0 v = 0 := by omega
      have hspec := hk0_spec v
      rw [hk] at hspec
      simp at hspec
    have hk0_le : ∀ v : V, k0 v ≤ d := fun v => by
      obtain ⟨k, hkd, _, hk⟩ := hp_none d v (hreach v)
      exact (Nat.find_min' (hp_all (some v)) hk).trans hkd
    have hk0_eq_one_iff : ∀ v : V, k0 v = 1 ↔ parent v = none := fun v => by
      constructor
      · intro hk
        have hspec := hk0_spec v
        rw [hk] at hspec
        simpa [p] using hspec
      · intro hpar
        have h1 : p^[1] (some v) = none := by simpa [p] using hpar
        have hle1 : k0 v ≤ 1 := Nat.find_min' (hp_all (some v)) h1
        have hge1 := hk0_pos v
        omega
    have hk0_step : ∀ {v q : V}, parent v = some q → k0 v = k0 q + 1 := by
      intro v q hpv
      have hne1 : k0 v ≠ 1 := by
        intro h1
        have := (hk0_eq_one_iff v).mp h1
        rw [hpv] at this
        cases this
      have hge2 : 2 ≤ k0 v := by have := hk0_pos v; omega
      have h_upper : k0 v ≤ k0 q + 1 := by
        refine Nat.find_min' (hp_all (some v)) ?_
        rw [Function.iterate_succ_apply]
        simpa [p, hpv] using hk0_spec q
      have h_lower : k0 q ≤ k0 v - 1 := by
        refine Nat.find_min' (hp_all (some q)) ?_
        have hspec := hk0_spec v
        rw [show k0 v = (k0 v - 1) + 1 by omega, Function.iterate_succ_apply] at hspec
        simpa [p, hpv] using hspec
      omega
    let stepDepth : V → ℕ := fun v => k0 v - 1
    have hsd_none : ∀ v : V, parent v = none → stepDepth v = 0 := fun v hv => by
      dsimp only [stepDepth]
      rw [(hk0_eq_one_iff v).mpr hv]
    have hsd_step : ∀ {v q : V}, parent v = some q → stepDepth v = stepDepth q + 1 := by
      intro v q hpv
      have hq := hk0_pos q
      have hkv := hk0_step hpv
      dsimp only [stepDepth]
      omega
    have hwalk_le : ∀ {a b : V} (w : F.Walk a b), stepDepth a ≤ w.length + stepDepth b := by
      intro a b w
      induction w with
      | nil => simp
      | @cons a c b hac w ih =>
        have hstep_adj : stepDepth a ≤ stepDepth c + 1 := by
          rcases (hF_adj a c).mp hac with ⟨_, hpa | hpc⟩
          · rw [hsd_step hpa]
          · rw [hsd_step hpc]; omega
        rw [SimpleGraph.Walk.length_cons]
        omega
    have exists_root_walk : ∀ (m : ℕ) (x : V),
        stepDepth x = m → ∃ r : V, parent r = none ∧ ∃ w : F.Walk x r, w.length = m := by
      intro m
      induction m with
      | zero =>
        intro x hx
        have hkv : k0 x = 1 := by have := hk0_pos x; dsimp only [stepDepth] at hx; omega
        exact ⟨x, (hk0_eq_one_iff x).mp hkv, SimpleGraph.Walk.nil, rfl⟩
      | succ m ih =>
        intro x hx
        cases hpx : parent x with
        | none =>
          have h0 := hsd_none x hpx
          omega
        | some q =>
          have hxq_sd := hsd_step hpx
          have hm : stepDepth q = m := by omega
          have hne : x ≠ q := by
            intro heq
            subst heq
            omega
          have hadj : F.Adj x q := (hF_adj x q).mpr ⟨hne, Or.inl hpx⟩
          obtain ⟨r, hr, w, hw⟩ := ih q hm
          exact ⟨r, hr, SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
    have hdist_eq : ∀ x : V, F.dist x (hF.rootOf x) = stepDepth x := by
      intro x
      obtain ⟨r', hr', w', hw'⟩ := exists_root_walk (stepDepth x) x rfl
      have hr'_root : r' ∈ roots := (hmem_roots r').mpr hr'
      have hreach' : F.Reachable x r' := ⟨w'⟩
      have hcc : F.connectedComponentMk r' = F.connectedComponentMk x :=
        SimpleGraph.ConnectedComponent.sound hreach'.symm
      have hr'_eq : r' = hF.rootOf x := by
        exact (hF.existsUnique_root (F.connectedComponentMk x)).choose_spec.2 r' ⟨hr'_root, hcc⟩
      have hle_dist : F.dist x (hF.rootOf x) ≤ stepDepth x := by
        rw [← hr'_eq, ← hw']
        exact SimpleGraph.dist_le w'
      obtain ⟨w0, hw0⟩ := (hF.reachable_rootOf x).exists_walk_length_eq_dist
      have hge_dist := hwalk_le w0
      have hr0_none : parent (hF.rootOf x) = none := (hmem_roots _).mp (hF.rootOf_mem_roots x)
      rw [hw0, hsd_none _ hr0_none, add_zero] at hge_dist
      omega
    have hdepth_le : SimpleGraph.rootedForestDepth hF ≤ d := by
      by_cases hV : IsEmpty V
      · simp [SimpleGraph.rootedForestDepth_of_isEmpty]
      · have hneV : Nonempty V := not_isEmpty_iff.mp hV
        rw [SimpleGraph.rootedForestDepth_def]
        refine ciSup_le fun v => ?_
        rw [hdist_eq v]
        have hv1 := hk0_pos v
        have hvd := hk0_le v
        dsimp only [stepDepth]
        omega
    have hparent_forest : ∀ {x y : V}, parent x = some y → hF.forestParent x = y := by
      intro x y hpx
      have hx_sd := hsd_step hpx
      have hne : x ≠ y := by intro heq; subst heq; omega
      have hadj : F.Adj x y := (hF_adj x y).mpr ⟨hne, Or.inl hpx⟩
      have hroot : hF.rootOf y = hF.rootOf x := (hF.rootOf_eq_of_adj hadj).symm
      have hne_root : x ≠ hF.rootOf x := by
        intro heq
        have hr : parent (hF.rootOf x) = none := (hmem_roots _).mp (hF.rootOf_mem_roots x)
        rw [← heq, hpx] at hr
        cases hr
      refine (hF.forestParent_eq_iff x y).mpr (Or.inr ⟨hne_root, hadj, ?_⟩)
      rw [← hroot, hdist_eq y, hroot, hdist_eq x]
      omega
    have hanc_to_forest : ∀ {u v : V},
        IsOptionForestAncestor parent u v → hF.IsForestAncestor u v := by
      intro u v huv
      induction huv with
      | refl => exact SimpleGraph.isForestAncestor_self hF u
      | @tail b c _ hbc ih =>
        have hstep : hF.IsForestAncestor b c :=
          SimpleGraph.isForestAncestor_iff.mpr ⟨1, by simpa using hparent_forest hbc⟩
        exact ih.trans hstep
    rw [SimpleGraph.hasTreedepthLe_iff]
    refine ⟨F, roots, hF, ?_, hdepth_le⟩
    intro u v huv
    rw [SimpleGraph.rootedForestClosure_adj]
    refine ⟨G.ne_of_adj huv, ?_⟩
    rcases hadj_anc u v huv with h1 | h2
    · exact Or.inl (hanc_to_forest h1)
    · exact Or.inr (hanc_to_forest h2)

/-- Symmetry of biclique sides. -/
theorem IsBiclique.symm {G : SimpleGraph V} {i j : ℕ} {S T : Finset V}
    (h : IsBiclique G i j S T) : IsBiclique G j i T S :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun t ht s hs => (h.2.2.2 s hs t ht).symm⟩

/-- Monotonicity of `IsBiclique` under spanning supergraphs. -/
theorem IsBiclique.mono {G H : SimpleGraph V} {i j : ℕ} {S T : Finset V}
    (h : IsBiclique G i j S T) (hle : G ≤ H) : IsBiclique H i j S T :=
  ⟨h.1, h.2.1, h.2.2.1, fun s hs t ht => hle (h.2.2.2 s hs t ht)⟩

/-- Monotonicity of `HasBiclique` under spanning supergraphs. -/
theorem HasBiclique.mono {G H : SimpleGraph V} {i j : ℕ}
    (h : HasBiclique G i j) (hle : G ≤ H) : HasBiclique H i j := by
  obtain ⟨S, T, hST⟩ := h
  exact ⟨S, T, hST.mono hle⟩

/-- Shrinking a biclique to smaller side sizes. -/
theorem HasBiclique.of_le {G : SimpleGraph V} {i i' j j' : ℕ}
    (h : HasBiclique G i' j') (hi : i ≤ i') (hj : j ≤ j') : HasBiclique G i j := by
  obtain ⟨S', T', hdisj, hS', hT', hadj⟩ := h
  obtain ⟨S, hSS', hScard⟩ := Finset.exists_subset_card_eq (hS' ▸ hi)
  obtain ⟨T, hTT', hTcard⟩ := Finset.exists_subset_card_eq (hT' ▸ hj)
  exact ⟨S, T, hdisj.mono hSS' hTT', hScard, hTcard,
    fun s hs t ht => hadj s (hSS' hs) t (hTT' ht)⟩

/-- Pushing a biclique forward along a graph embedding. -/
theorem IsBiclique.map_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {i j : ℕ} {S T : Finset V} (h : IsBiclique G i j S T) :
    IsBiclique H i j (S.map f.toEmbedding) (T.map f.toEmbedding) := by
  refine ⟨Finset.disjoint_map f.toEmbedding |>.mpr h.1, by simp [h.2.1], by simp [h.2.2.1], ?_⟩
  intro s' hs' t' ht'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hs'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp ht'
  exact f.map_rel_iff.mpr (h.2.2.2 s hs t ht)

/-- Pushing `HasBiclique` along a graph embedding. -/
theorem HasBiclique.map_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {i j : ℕ} (h : HasBiclique G i j) : HasBiclique H i j := by
  obtain ⟨S, T, hST⟩ := h
  exact ⟨_, _, hST.map_embedding f⟩

/-- Graph isomorphisms preserve `HasBiclique`. -/
theorem hasBiclique_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {i j : ℕ} :
    HasBiclique G i j ↔ HasBiclique H i j :=
  ⟨fun h => h.map_embedding e.toEmbedding, fun h => h.map_embedding e.symm.toEmbedding⟩

/-- Graph isomorphisms preserve `IsBicliqueFree`. -/
theorem isBicliqueFree_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {i j : ℕ} :
    IsBicliqueFree G i j ↔ IsBicliqueFree H i j :=
  not_congr (hasBiclique_iso_iff e)

/-- `G - D` has a biclique `K_{i, j}` if and only if `G` has a biclique `K_{i, j}` disjoint
from `D`. -/
theorem hasBiclique_induce_compl_iff {G : SimpleGraph V} {i j : ℕ} {D : Finset V} :
    HasBiclique (G.induce (Dᶜ : Set V)) i j ↔
      ∃ S T : Finset V, IsBiclique G i j S T ∧ Disjoint D S ∧ Disjoint D T := by
  constructor
  · rintro ⟨S, T, hdisj, hScard, hTcard, hadj⟩
    let emb : (Dᶜ : Set V) ↪ V := Function.Embedding.subtype _
    refine ⟨S.map emb, T.map emb,
      ⟨Finset.disjoint_map emb |>.mpr hdisj, by simp [hScard], by simp [hTcard], ?_⟩, ?_, ?_⟩
    · intro s hs t ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
      exact hadj s' hs' t' ht'
    · rw [Finset.disjoint_left]
      intro v hvD hvS
      obtain ⟨⟨v', hv'⟩, _, rfl⟩ := Finset.mem_map.mp hvS
      exact hv' hvD
    · rw [Finset.disjoint_left]
      intro v hvD hvT
      obtain ⟨⟨v', hv'⟩, _, rfl⟩ := Finset.mem_map.mp hvT
      exact hv' hvD
  · rintro ⟨S, T, ⟨hdisj, hScard, hTcard, hadj⟩, hDS, hDT⟩
    have hSsub : ∀ v ∈ S, v ∈ (Dᶜ : Set V) := fun _ hv => Finset.disjoint_right.mp hDS hv
    have hTsub : ∀ v ∈ T, v ∈ (Dᶜ : Set V) := fun _ hv => Finset.disjoint_right.mp hDT hv
    refine ⟨liftFinset S hSsub, liftFinset T hTsub, ?_,
      (card_liftFinset S hSsub).trans hScard, (card_liftFinset T hTsub).trans hTcard, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      exact Finset.disjoint_left.mp hdisj (mem_liftFinset.mp hxS) (mem_liftFinset.mp hxT)
    · intro s hs t ht
      exact hadj s.1 (mem_liftFinset.mp hs) t.1 (mem_liftFinset.mp ht)

/-- A vertex set `D` is a \textsc{BFVD} solution iff `D.card ≤ k` and `D` hits `S ∪ T` for every
biclique `(S, T)` of `G`. -/
theorem isBFVDSolution_iff_hits {G : SimpleGraph V} {i j k : ℕ} {D : Finset V} :
    IsBFVDSolution G i j k D ↔
      D.card ≤ k ∧ ∀ S T : Finset V, IsBiclique G i j S T → ¬ (Disjoint D S ∧ Disjoint D T) := by
  simp only [IsBFVDSolution, IsBicliqueFree, hasBiclique_induce_compl_iff, not_exists, not_and]

private lemma hasBFVDSolution_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {i j k : ℕ} (h : HasBFVDSolution G i j k) : HasBFVDSolution H i j k := by
  obtain ⟨D, hD⟩ := h
  rw [isBFVDSolution_iff_hits] at hD
  refine ⟨D.map φ.toEquiv.toEmbedding, isBFVDSolution_iff_hits.mpr ⟨by simp [hD.1], ?_⟩⟩
  intro S T hST ⟨hDS, hDT⟩
  have hST' : IsBiclique G i j (S.map φ.symm.toEquiv.toEmbedding)
      (T.map φ.symm.toEquiv.toEmbedding) := hST.map_embedding φ.symm.toEmbedding
  refine hD.2 _ _ hST' ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvD hvS
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_map.mp hvS
    have hwD : w ∈ D.map φ.toEquiv.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨φ.symm w, hvD, by simp⟩
    exact Finset.disjoint_left.mp hDS hwD hwS
  · rw [Finset.disjoint_left]
    intro v hvD hvT
    obtain ⟨w, hwT, rfl⟩ := Finset.mem_map.mp hvT
    have hwD : w ∈ D.map φ.toEquiv.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨φ.symm w, hvD, by simp⟩
    exact Finset.disjoint_left.mp hDT hwD hwT

/-- Graph isomorphisms preserve `HasBFVDSolution`. -/
theorem hasBFVDSolution_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {i j k : ℕ} : HasBFVDSolution G i j k ↔ HasBFVDSolution H i j k :=
  ⟨hasBFVDSolution_of_iso e, hasBFVDSolution_of_iso e.symm⟩

/-- Finite-graph characterization of `IsBDDSolution` via `Finset.card` and `neighborFinset`. -/
theorem isBDDSolution_iff_degree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r k : ℕ} {D : Finset V} :
    IsBDDSolution G r k D ↔ D.card ≤ k ∧ ∀ v : V, v ∉ D → (G.neighborFinset v \ D).card ≤ r := by
  refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
  have hset : G.neighborSet v \ (D : Set V) = ((G.neighborFinset v \ D : Finset V) : Set V) := by
    ext u
    simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Finite-graph characterization of `IsWBDDSolution` via `Finset.card` and `neighborFinset`. -/
theorem isWBDDSolution_iff_degree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r k : ℕ} {w : V → ℕ} {D : Finset V} :
    IsWBDDSolution G r k w D ↔
      D.card ≤ k ∧ ∀ v : V, v ∉ D → (G.neighborFinset v \ D).card + w v ≤ r := by
  refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
  have hset : G.neighborSet v \ (D : Set V) = ((G.neighborFinset v \ D : Finset V) : Set V) := by
    ext u
    simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

/-- \textsc{BDD} is the zero-weight special case of \textsc{WBDD}. -/
theorem isBDDSolution_iff_isWBDDSolution_zero {G : SimpleGraph V} {r k : ℕ} {D : Finset V} :
    IsBDDSolution G r k D ↔ IsWBDDSolution G r k (fun _ => 0) D := by
  simp [IsBDDSolution, IsWBDDSolution]

private lemma hasBDDSolution_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {r k : ℕ} (h : HasBDDSolution G r k) : HasBDDSolution H r k := by
  obtain ⟨D, hcard, hdeg⟩ := h
  refine ⟨D.map φ.toEquiv.toEmbedding, by simp [hcard], fun w hw => ?_⟩
  have hv : φ.symm w ∉ D := fun hmem =>
    hw (Finset.mem_map.mpr ⟨φ.symm w, hmem, by simp⟩)
  have himg : H.neighborSet w \ ((D.map φ.toEquiv.toEmbedding : Finset W) : Set W) =
      φ '' (G.neighborSet (φ.symm w) \ (D : Set V)) := by
    ext u
    simp only [Set.mem_sdiff, mem_neighborSet, Finset.mem_coe, Finset.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Set.mem_image]
    constructor
    · rintro ⟨hadj, huD⟩
      refine ⟨φ.symm u, ⟨?_, fun hmem => huD ⟨φ.symm u, hmem, by simp⟩⟩, by simp⟩
      exact (φ.symm.map_rel_iff).mpr hadj
    · rintro ⟨a, ⟨hadj, haD⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : H.Adj (φ (φ.symm w)) (φ a) := φ.map_rel_iff.mpr hadj
        simpa using h1
      · rintro ⟨b, hbD, hab⟩
        exact haD (φ.injective hab ▸ hbD)
  rw [himg, φ.injective.encard_image]
  exact hdeg (φ.symm w) hv

/-- Graph isomorphisms preserve `HasBDDSolution`. -/
theorem hasBDDSolution_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r k : ℕ} : HasBDDSolution G r k ↔ HasBDDSolution H r k :=
  ⟨hasBDDSolution_of_iso e, hasBDDSolution_of_iso e.symm⟩

/-- Section 1 observation: `D` is a \textsc{BDD} solution for `(G, r, k)` if and only if `D` is a
\textsc{BFVD} solution for `(G, 1, r + 1, k)`. -/
theorem isBDDSolution_iff_isBFVDSolution {G : SimpleGraph V} {r k : ℕ} {D : Finset V} :
    IsBDDSolution G r k D ↔ IsBFVDSolution G 1 (r + 1) k D := by
  classical
  rw [IsBDDSolution, isBFVDSolution_iff_hits]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hdeg S T ⟨_, hScard, hTcard, hadj⟩ ⟨hDS, hDT⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
    have hvD : v ∉ D := Finset.disjoint_right.mp hDS (Finset.mem_singleton_self v)
    have hsub : (T : Set V) ⊆ G.neighborSet v \ (D : Set V) := by
      intro t ht
      refine ⟨hadj v (Finset.mem_singleton_self v) t ht, Finset.disjoint_right.mp hDT ht⟩
    have hcard_le : ((r + 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v \ (D : Set V)).encard := by
      calc ((r + 1 : ℕ) : ℕ∞) = (T : Set V).encard := by
            rw [Set.encard_coe_eq_coe_finsetCard, hTcard]
        _ ≤ (G.neighborSet v \ (D : Set V)).encard := Set.encard_le_encard hsub
    have hlt : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hcard_le.trans (hdeg v hvD)
    exact Nat.not_succ_le_self r (Nat.cast_le.mp hlt)
  · intro hno v hvD
    by_contra hgt
    rw [not_le] at hgt
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v \ (D : Set V)).encard := by
      cases hval : (G.neighborSet v \ (D : Set V)).encard with
      | top => exact le_top
      | coe m =>
        rw [hval] at hgt
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
    obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hle
    have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
    let Tf : Finset V := hTfin.toFinset
    have hTf_card : Tf.card = r + 1 := by
      have : (Tf.card : ℕ∞) = (r + 1 : ℕ) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hTcard]
      exact Nat.cast_injective this
    have hTf_mem : ∀ t ∈ Tf, G.Adj v t ∧ t ∉ D := fun t ht =>
      hTsub (hTfin.mem_toFinset.mp ht)
    have hdisj : Disjoint ({v} : Finset V) Tf := by
      rw [Finset.disjoint_singleton_left]
      intro hvTf
      exact (hTf_mem v hvTf).1.ne rfl
    have hbic : IsBiclique G 1 (r + 1) {v} Tf := by
      refine ⟨hdisj, Finset.card_singleton v, hTf_card, ?_⟩
      intro s hs t ht
      rw [Finset.mem_singleton.mp hs]
      exact (hTf_mem t ht).1
    refine hno {v} Tf hbic ⟨Finset.disjoint_singleton_right.mpr hvD, ?_⟩
    rw [Finset.disjoint_right]
    intro t ht
    exact (hTf_mem t ht).2

/-- Section 1 equivalence: `(G, r, k)` is a yes-instance of \textsc{BDD} iff `(G, 1, r + 1, k)` is
a yes-instance of \textsc{BFVD}. -/
theorem hasBDDSolution_iff_hasBFVDSolution {G : SimpleGraph V} {r k : ℕ} :
    HasBDDSolution G r k ↔ HasBFVDSolution G 1 (r + 1) k :=
  exists_congr fun _ => isBDDSolution_iff_isBFVDSolution

/-- Section 1 special case: `(G, 0, k)` is a yes-instance of \textsc{BDD} iff `G` has a vertex
cover of size at most `k`. -/
theorem hasBDDSolution_zero_iff_vertexCover {G : SimpleGraph V} {k : ℕ} :
    HasBDDSolution G 0 k ↔ ∃ D : Finset V, D.card ≤ k ∧ G.IsVertexCover (D : Set V) := by
  refine exists_congr fun D => and_congr_right fun _ => ?_
  constructor
  · intro hdeg u v hadj
    by_contra hnot
    push Not at hnot
    have hmem : v ∈ G.neighborSet u \ (D : Set V) := ⟨hadj, hnot.2⟩
    have hpos : (1 : ℕ∞) ≤ (G.neighborSet u \ (D : Set V)).encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨v, hmem⟩
    have hzero : (G.neighborSet u \ (D : Set V)).encard ≤ 0 := by simpa using hdeg u hnot.1
    exact absurd (hpos.trans hzero) (by decide)
  · intro hvc v hvD
    have hemp : G.neighborSet v \ (D : Set V) = ∅ := by
      ext u
      simp only [Set.mem_sdiff, mem_neighborSet, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro hadj
      exact (hvc hadj).resolve_left hvD
    simp [hemp]

/-! ### Biclique-freeness under degeneracy, acyclicity, and edgelessness -/

/-- An edgeless graph is `K_{i, j}`-free whenever `1 ≤ i` and `1 ≤ j`. -/
theorem isBicliqueFree_of_edgeless {G : SimpleGraph V} {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hG : G = ⊥) : IsBicliqueFree G i j := by
  rintro ⟨S, T, _, hScard, hTcard, hadj⟩
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hbot : (⊥ : SimpleGraph V).Adj s t := hG ▸ hadj s hs t ht
  exact hbot

/-- A `d`-degenerate graph contains no biclique `K_{i, j}` with `d < i ≤ j`. -/
theorem isBicliqueFree_of_degeneracy_lt [Finite V] {G : SimpleGraph V} {i j : ℕ}
    (hi : G.degeneracy < i) (hij : i ≤ j) : IsBicliqueFree G i j := by
  classical
  let _ := Fintype.ofFinite V
  rintro ⟨S, T, hdisj, hScard, hTcard, hadj⟩
  have hdeg := G.isDegenerate_degeneracy_of_finite
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp hdeg
  have hne : ((S ∪ T : Finset V).image ord.symm).Nonempty := by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨ord.symm s, Finset.mem_image_of_mem _ (Finset.mem_union_left T hs)⟩
  let m := ((S ∪ T : Finset V).image ord.symm).max' hne
  have hm_mem : ord m ∈ S ∪ T := by
    obtain ⟨v, hv, hvm⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    have heq : ord m = v := by dsimp only [m]; rw [← hvm]; simp
    exact heq ▸ hv
  have hm_earlier : ∀ w ∈ S ∪ T, G.Adj w (ord m) → ord.symm w ∈ G.earlierNeighborFinset ord m := by
    intro w hw hadjw
    rw [SimpleGraph.mem_earlierNeighborFinset, Equiv.apply_symm_apply]
    refine ⟨lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)) ?_, hadjw⟩
    intro heq
    have hw_eq : w = ord m := by rw [← heq]; simp
    exact hadjw.ne hw_eq
  have hle_d : (G.earlierNeighborFinset ord m).card ≤ G.degeneracy :=
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) m
  rcases Finset.mem_union.mp hm_mem with hmS | hmT
  · have hsub : T.image ord.symm ⊆ G.earlierNeighborFinset ord m := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact hm_earlier t (Finset.mem_union_right S ht) (hadj (ord m) hmS t ht).symm
    have hcard : j ≤ (G.earlierNeighborFinset ord m).card := by
      calc j = T.card := hTcard.symm
        _ = (T.image ord.symm).card := (Finset.card_image_of_injective T ord.symm.injective).symm
        _ ≤ (G.earlierNeighborFinset ord m).card := Finset.card_le_card hsub
    omega
  · have hsub : S.image ord.symm ⊆ G.earlierNeighborFinset ord m := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact hm_earlier s (Finset.mem_union_left T hs) (hadj s hs (ord m) hmT)
    have hcard : i ≤ (G.earlierNeighborFinset ord m).card := by
      calc i = S.card := hScard.symm
        _ = (S.image ord.symm).card := (Finset.card_image_of_injective S ord.symm.injective).symm
        _ ≤ (G.earlierNeighborFinset ord m).card := Finset.card_le_card hsub
    omega

/-- An acyclic graph (forest) contains no biclique `K_{i, j}` with `2 ≤ i ≤ j` (since `K_{2, 2}`
is a 4-cycle). -/
theorem isBicliqueFree_of_isAcyclic {G : SimpleGraph V} {i j : ℕ}
    (hi : 2 ≤ i) (hij : i ≤ j) (hacyc : G.IsAcyclic) : IsBicliqueFree G i j := by
  rintro ⟨S, T, _, hScard, hTcard, hadj⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have h1 : G.Adj s₁ t₁ := hadj s₁ hs₁ t₁ ht₁
  have h2 : G.Adj t₁ s₂ := (hadj s₂ hs₂ t₁ ht₁).symm
  have h3 : G.Adj s₂ t₂ := hadj s₂ hs₂ t₂ ht₂
  have h4 : G.Adj t₂ s₁ := (hadj s₁ hs₁ t₂ ht₂).symm
  let c : G.Walk s₁ s₁ := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
  have hst11 : s₁ ≠ t₁ := h1.ne
  have hst12 : s₁ ≠ t₂ := h4.ne.symm
  have hst21 : s₂ ≠ t₁ := h2.ne.symm
  have hst22 : s₂ ≠ t₂ := h3.ne
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> tauto
    · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> tauto
  exact hacyc c hcyc

/-! ### Parameter inequalities: degeneracy vs vertex cover and feedback vertex number -/

/-- Every graph with a vertex cover `X` has degeneracy at most `X.card`. -/
theorem degeneracy_le_card_of_isVertexCover {G : SimpleGraph V} {X : Finset V}
    (hX : G.IsVertexCover (X : Set V)) : G.degeneracy ≤ X.card := by
  refine SimpleGraph.IsSubgraphDegenerate.degeneracy_le fun S _ hSne => ?_
  by_cases hsub : S ⊆ (X : Set V)
  · obtain ⟨v, hv⟩ := hSne
    refine ⟨v, hv, ?_⟩
    have hle : { w ∈ S | G.Adj v w } ⊆ (X : Set V) := fun _ hw => hsub hw.1
    exact (Set.ncard_le_ncard hle X.finite_toSet).trans (by simp)
  · obtain ⟨v, hvS, hvX⟩ := Set.not_subset.mp hsub
    refine ⟨v, hvS, ?_⟩
    have hle : { w ∈ S | G.Adj v w } ⊆ (X : Set V) := fun _ hw => (hX hw.2).resolve_left hvX
    exact (Set.ncard_le_ncard hle X.finite_toSet).trans (by simp)

/-- Parameter inequality $d(G) \le \mathrm{vc}(G)$ (Figure 1). -/
theorem degeneracy_le_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    G.degeneracy ≤ G.vertexCoverNum.toNat := by
  obtain ⟨X, hXcard, hXvc⟩ := G.vertexCoverNum_exists
  have hfin : X.Finite := Set.toFinite X
  have hcard : hfin.toFinset.card = G.vertexCoverNum.toNat := by
    have h1 : (hfin.toFinset.card : ℕ∞) = G.vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hXcard]
    rw [← h1]
    simp
  rw [← hcard]
  exact degeneracy_le_card_of_isVertexCover (by simpa [Set.Finite.coe_toFinset] using hXvc)

/-- Every graph with a feedback vertex set `D` has degeneracy at most `D.card + 1`. -/
theorem degeneracy_le_card_add_one_of_isFeedbackVertexSet [Finite V] {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsFeedbackVertexSet (D : Set V)) : G.degeneracy ≤ D.card + 1 := by
  refine SimpleGraph.IsSubgraphDegenerate.degeneracy_le fun S hSfin hSne => ?_
  by_cases hsub : S ⊆ (D : Set V)
  · obtain ⟨v, hv⟩ := hSne
    refine ⟨v, hv, ?_⟩
    have hle : { w ∈ S | G.Adj v w } ⊆ (D : Set V) := fun _ hw => hsub hw.1
    exact (Set.ncard_le_ncard hle D.finite_toSet).trans (by rw [Set.ncard_coe_finset]; omega)
  · have hdiff_ne : (S \ (D : Set V)).Nonempty := Set.nonempty_of_not_subset hsub
    let F := G.induce ((D : Set V)ᶜ)
    have hFsub : F.IsSubgraphDegenerate 1 :=
      (SimpleGraph.IsAcyclic.isDegenerate_one
        (SimpleGraph.isFeedbackVertexSet_iff.mp hD)).isSubgraphDegenerate
    let T : Set ↑((D : Set V)ᶜ) := Subtype.val ⁻¹' (S \ (D : Set V))
    have hTfin : T.Finite := Set.toFinite T
    have hTne : T.Nonempty := by
      obtain ⟨v, hvS, hvD⟩ := hdiff_ne
      exact ⟨⟨v, hvD⟩, hvS, hvD⟩
    obtain ⟨v, hvT, hvcard⟩ := hFsub T hTfin hTne
    refine ⟨v.1, hvT.1, ?_⟩
    have hsplit : { w ∈ S | G.Adj v.1 w } ⊆
        (D : Set V) ∪ Subtype.val '' { w ∈ T | F.Adj v w } := by
      intro w ⟨hwS, hadj⟩
      by_cases hwD : w ∈ (D : Set V)
      · exact Or.inl hwD
      · exact Or.inr ⟨⟨w, hwD⟩, ⟨⟨hwS, hwD⟩, hadj⟩, rfl⟩
    calc { w ∈ S | G.Adj v.1 w }.ncard
        ≤ ((D : Set V) ∪ Subtype.val '' { w ∈ T | F.Adj v w }).ncard :=
          Set.ncard_le_ncard hsplit (D.finite_toSet.union (Set.toFinite _))
      _ ≤ (D : Set V).ncard + (Subtype.val '' { w ∈ T | F.Adj v w }).ncard :=
          Set.ncard_union_le _ _
      _ ≤ D.card + 1 := by
          rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Nat.add_le_add_left hvcard D.card

/-- Parameter inequality $d(G) \le \mathrm{fvn}(G) + 1$ (Section 4 remark, line 557). -/
theorem degeneracy_le_feedbackVertexNum_add_one [Finite V] (G : SimpleGraph V) :
    G.degeneracy ≤ G.feedbackVertexNum.toNat + 1 := by
  obtain ⟨D, hDcard, hDfvs⟩ := G.feedbackVertexNum_exists
  have hfin : D.Finite := Set.toFinite D
  have hcard : hfin.toFinset.card = G.feedbackVertexNum.toNat := by
    have h1 : (hfin.toFinset.card : ℕ∞) = G.feedbackVertexNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hDcard]
    rw [← h1]
    simp
  rw [← hcard]
  exact degeneracy_le_card_add_one_of_isFeedbackVertexSet
    (by simpa [Set.Finite.coe_toFinset] using hDfvs)

/-- If `1 ≤ i`, `1 ≤ j`, and `G.vertexCoverNum.toNat ≤ k`, then `(G, i, j, k)` is a yes-instance
of \textsc{BFVD} (Proposition 2 base case). -/
theorem hasBFVDSolution_of_vertexCoverNum_le [Finite V] {G : SimpleGraph V} {i j k : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : G.vertexCoverNum.toNat ≤ k) :
    HasBFVDSolution G i j k := by
  obtain ⟨X, hXcard, hXvc⟩ := G.vertexCoverNum_exists
  have hfin : X.Finite := Set.toFinite X
  have hcard : hfin.toFinset.card = G.vertexCoverNum.toNat := by
    have h1 : (hfin.toFinset.card : ℕ∞) = G.vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hXcard]
    rw [← h1]
    simp
  refine ⟨hfin.toFinset, hcard.le.trans hk, isBicliqueFree_of_edgeless hi hj ?_⟩
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, bot_adj, iff_false]
  intro hadj
  have hmem : u ∈ X ∨ v ∈ X := hXvc hadj
  exact hmem.elim (fun h => hu (hfin.mem_toFinset.mpr h)) (fun h => hv (hfin.mem_toFinset.mpr h))

/-- If `2 ≤ i ≤ j` and `G.feedbackVertexNum.toNat ≤ k`, then `(G, i, j, k)` is a yes-instance of
\textsc{BFVD} (Corollary 9, `main.tex:553–555`). -/
theorem hasBFVDSolution_of_feedbackVertexNum_le [Finite V] {G : SimpleGraph V} {i j k : ℕ}
    (hi : 2 ≤ i) (hij : i ≤ j) (hk : G.feedbackVertexNum.toNat ≤ k) :
    HasBFVDSolution G i j k := by
  obtain ⟨D, hDcard, hDfvs⟩ := G.feedbackVertexNum_exists
  have hfin : D.Finite := Set.toFinite D
  have hcard : hfin.toFinset.card = G.feedbackVertexNum.toNat := by
    have h1 : (hfin.toFinset.card : ℕ∞) = G.feedbackVertexNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hDcard]
    rw [← h1]
    simp
  refine ⟨hfin.toFinset, hcard.le.trans hk, isBicliqueFree_of_isAcyclic hi hij ?_⟩
  have heq : ((hfin.toFinset : Set V)ᶜ) = Dᶜ := by rw [Set.Finite.coe_toFinset]
  rw [heq]
  exact SimpleGraph.isFeedbackVertexSet_iff.mp hDfvs

/-! ### Rule 1 (`main.tex:411–414`) and Lemma 1 (`main.tex:427–431`) -/

/-- Every edge of `bicliqueCore G i j` is an edge of `G`. -/
theorem bicliqueCore_le (G : SimpleGraph V) (i j : ℕ) : bicliqueCore G i j ≤ G := by
  intro u v h
  obtain ⟨S, T, hST, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := h
  · exact hST.2.2.2 u hu v hv
  · exact (hST.2.2.2 v hv u hu).symm

/-- `bicliqueCore G i j` has the exact same `K_{i, j}` bicliques as `G`. -/
theorem isBiclique_bicliqueCore_iff {G : SimpleGraph V} {i j : ℕ} {S T : Finset V} :
    IsBiclique (bicliqueCore G i j) i j S T ↔ IsBiclique G i j S T := by
  refine ⟨fun h => h.mono (bicliqueCore_le G i j), fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩⟩
  intro s hs t ht
  exact ⟨S, T, h, Or.inl ⟨hs, ht⟩⟩

/-- **Rule 1 (`main.tex:411–414`), edge form**: deleting edges not part of any
`K_{i, j}` preserves \textsc{BFVD} solutions identically. -/
theorem rule1_edge_isBFVDSolution_iff {G : SimpleGraph V} {i j k : ℕ} {D : Finset V} :
    IsBFVDSolution G i j k D ↔ IsBFVDSolution (bicliqueCore G i j) i j k D := by
  simp only [isBFVDSolution_iff_hits, isBiclique_bicliqueCore_iff]

/-- **Rule 1 (`main.tex:411–414`), full form**: deleting all vertices and edges not
part of any `K_{i, j}` preserves existence of a \textsc{BFVD} solution of size at most `k`. -/
theorem rule1_hasBFVDSolution_iff {G : SimpleGraph V} {i j k : ℕ} :
    HasBFVDSolution G i j k ↔ HasBFVDSolution (bicliqueCoreInduced G i j) i j k := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    rw [isBFVDSolution_iff_hits] at hD
    let D' : Finset { v : V // PartOfBicliqueVert G i j v } :=
      D.subtype (PartOfBicliqueVert G i j)
    have hD'card : D'.card ≤ k := by
      have hle : D'.card ≤ D.card := by
        simpa [D', Finset.card_subtype] using Finset.card_filter_le D (PartOfBicliqueVert G i j)
      exact hle.trans hD.1
    refine ⟨D', isBFVDSolution_iff_hits.mpr ⟨hD'card, ?_⟩⟩
    intro S' T' hST' ⟨hDS', hDT'⟩
    let emb : { v : V // PartOfBicliqueVert G i j v } ↪ V := Function.Embedding.subtype _
    have hST : IsBiclique G i j (S'.map emb) (T'.map emb) := by
      refine ⟨(Finset.disjoint_map emb).mpr hST'.1, by simp [hST'.2.1], by simp [hST'.2.2.1], ?_⟩
      intro s hs t ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
      exact bicliqueCore_le G i j (hST'.2.2.2 s' hs' t' ht')
    refine hD.2 _ _ hST ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvD hvS
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hvS
      exact Finset.disjoint_left.mp hDS' (Finset.mem_subtype.mpr hvD) hs'
    · rw [Finset.disjoint_left]
      intro v hvD hvT
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp hvT
      exact Finset.disjoint_left.mp hDT' (Finset.mem_subtype.mpr hvD) ht'
  · rintro ⟨D', hD'⟩
    rw [isBFVDSolution_iff_hits] at hD'
    let emb : { v : V // PartOfBicliqueVert G i j v } ↪ V := Function.Embedding.subtype _
    refine ⟨D'.map emb, isBFVDSolution_iff_hits.mpr ⟨by simp [hD'.1], ?_⟩⟩
    intro S T hST ⟨hDS, hDT⟩
    have hSsub : ∀ v ∈ S, PartOfBicliqueVert G i j v := fun _ hv => ⟨S, T, hST, Or.inl hv⟩
    have hTsub : ∀ v ∈ T, PartOfBicliqueVert G i j v := fun _ hv => ⟨S, T, hST, Or.inr hv⟩
    let S' := liftFinset S hSsub
    let T' := liftFinset T hTsub
    have hST' : IsBiclique (bicliqueCoreInduced G i j) i j S' T' := by
      refine ⟨?_, (card_liftFinset S hSsub).trans hST.2.1,
        (card_liftFinset T hTsub).trans hST.2.2.1, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxS hxT
        exact Finset.disjoint_left.mp hST.1 (mem_liftFinset.mp hxS) (mem_liftFinset.mp hxT)
      · intro s hs t ht
        exact ⟨S, T, hST, Or.inl ⟨mem_liftFinset.mp hs, mem_liftFinset.mp ht⟩⟩
    refine hD'.2 S' T' hST' ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxD' hxS'
      exact Finset.disjoint_left.mp hDS (Finset.mem_map.mpr ⟨x, hxD', rfl⟩)
        (mem_liftFinset.mp hxS')
    · rw [Finset.disjoint_left]
      intro x hxD' hxT'
      exact Finset.disjoint_left.mp hDT (Finset.mem_map.mpr ⟨x, hxD', rfl⟩)
        (mem_liftFinset.mp hxT')

/-- **Rule 1 (`main.tex:411–414`), single-step vertex deletion**: deleting a vertex
`v` that belongs to no biclique `K_{i, j}` preserves \textsc{BFVD} solutions. -/
theorem rule1_delete_vert_iff {G : SimpleGraph V} {i j k : ℕ} {v : V}
    (hv : ¬ PartOfBicliqueVert G i j v) :
    HasBFVDSolution G i j k ↔ HasBFVDSolution (G.induce ({v}ᶜ : Set V)) i j k := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    rw [isBFVDSolution_iff_hits] at hD
    let D' : Finset ({v}ᶜ : Set V) := D.subtype (· ∈ ({v}ᶜ : Set V))
    have hD'card : D'.card ≤ k := by
      have hle : D'.card ≤ D.card := by
        simpa [D', Finset.card_subtype] using Finset.card_filter_le D (· ∈ ({v}ᶜ : Set V))
      exact hle.trans hD.1
    refine ⟨D', isBFVDSolution_iff_hits.mpr ⟨hD'card, ?_⟩⟩
    intro S' T' hST' ⟨hDS', hDT'⟩
    let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    have hST : IsBiclique G i j (S'.map emb) (T'.map emb) := by
      refine ⟨(Finset.disjoint_map emb).mpr hST'.1, by simp [hST'.2.1], by simp [hST'.2.2.1], ?_⟩
      intro s hs t ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
      exact hST'.2.2.2 s' hs' t' ht'
    refine hD.2 _ _ hST ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u huD huS
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp huS
      exact Finset.disjoint_left.mp hDS' (Finset.mem_subtype.mpr huD) hs'
    · rw [Finset.disjoint_left]
      intro u huD huT
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp huT
      exact Finset.disjoint_left.mp hDT' (Finset.mem_subtype.mpr huD) ht'
  · rintro ⟨D', hD'⟩
    rw [isBFVDSolution_iff_hits] at hD'
    let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    refine ⟨D'.map emb, isBFVDSolution_iff_hits.mpr ⟨by simp [hD'.1], ?_⟩⟩
    intro S T hST ⟨hDS, hDT⟩
    have hvS : v ∉ S := fun h => hv ⟨S, T, hST, Or.inl h⟩
    have hvT : v ∉ T := fun h => hv ⟨S, T, hST, Or.inr h⟩
    have hSsub : ∀ u ∈ S, u ∈ ({v}ᶜ : Set V) := fun _ hu heq => hvS (heq ▸ hu)
    have hTsub : ∀ u ∈ T, u ∈ ({v}ᶜ : Set V) := fun _ hu heq => hvT (heq ▸ hu)
    let S' := liftFinset S hSsub
    let T' := liftFinset T hTsub
    have hST' : IsBiclique (G.induce ({v}ᶜ : Set V)) i j S' T' := by
      refine ⟨?_, (card_liftFinset S hSsub).trans hST.2.1,
        (card_liftFinset T hTsub).trans hST.2.2.1, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxS hxT
        exact Finset.disjoint_left.mp hST.1 (mem_liftFinset.mp hxS) (mem_liftFinset.mp hxT)
      · intro s hs t ht
        exact hST.2.2.2 s.1 (mem_liftFinset.mp hs) t.1 (mem_liftFinset.mp ht)
    refine hD'.2 S' T' hST' ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxD' hxS'
      exact Finset.disjoint_left.mp hDS (Finset.mem_map.mpr ⟨x, hxD', rfl⟩)
        (mem_liftFinset.mp hxS')
    · rw [Finset.disjoint_left]
      intro x hxD' hxT'
      exact Finset.disjoint_left.mp hDT (Finset.mem_map.mpr ⟨x, hxD', rfl⟩)
        (mem_liftFinset.mp hxT')

/-- **Lemma 1 (`main.tex:427–431`)**: If Rule 1 has been applied exhaustively (so every edge
of `G` is part of some biclique `K_{i, j}`), then $\bigcup_{S \in \mathcal{S}_G} S$ is a vertex
cover of `G`. -/
theorem lemma_s_is_vc {G : SimpleGraph V} {i j : ℕ}
    (hrule1 : ∀ u v : V, G.Adj u v → PartOfBicliqueEdge G i j u v) :
    G.IsVertexCover (smallerSideUnion G i j) := by
  intro u v hadj
  obtain ⟨S, T, hST, ⟨hu, _⟩ | ⟨hv, _⟩⟩ := hrule1 u v hadj
  · exact Or.inl (Set.mem_biUnion ⟨T, hST⟩ hu)
  · exact Or.inr (Set.mem_biUnion ⟨T, hST⟩ hv)

/-- Corollary of Lemma 1: `smallerSideUnion (bicliqueCore G i j) i j` is always a vertex cover of
`bicliqueCore G i j`. -/
theorem bicliqueCore_isVertexCover_smallerSideUnion (G : SimpleGraph V) (i j : ℕ) :
    (bicliqueCore G i j).IsVertexCover (smallerSideUnion (bicliqueCore G i j) i j) := by
  refine lemma_s_is_vc fun u v hadj => ?_
  obtain ⟨S, T, hST, hside⟩ := hadj
  exact ⟨S, T, isBiclique_bicliqueCore_iff.mpr hST, hside⟩

end Combinatorial

/-! ### Encoded Problem Instances and Canonical Structural Parameters -/

section Complexity

/-- An instance `(graph, k, i, j)` of **Biclique-Free Vertex Deletion** (\textsc{BFVD}). -/
@[ext]
structure BFVDInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- The deletion budget `k`. -/
  k : ℕ
  /-- The smaller biclique side size `i`. -/
  i : ℕ
  /-- The larger biclique side size `j`. -/
  j : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BFVDInstance` as `(graph, k, i, j)` with `k, i, j` in binary. -/
enc_structure encBFVD : BFVDInstance where
  graph : encGraph,
  k : encNat,
  i : encNat,
  j : encNat

/-- The decision problem **Biclique-Free Vertex Deletion** (\textsc{BFVD}): valid instances have
`1 ≤ x.i ≤ x.j` and admit a vertex subset of size at most `x.k` hitting all `K_{x.i, x.j}`
subgraphs of `x.graph.induced`. -/
def BFVD : Set BFVDInstance :=
  { x | 1 ≤ x.i ∧ x.i ≤ x.j ∧ HasBFVDSolution x.graph.induced x.i x.j x.k }

/-- \textsc{BFVD} restricted to positive deletion budgets `1 ≤ x.k`, matching the paper's
positive-integer convention ($\mathbb{N} = \mathbb{Z}_{\ge 1}$, `main.tex:328`). -/
def BFVDPosK : Set BFVDInstance :=
  { x | 1 ≤ x.k ∧ x ∈ BFVD }

/-- \textsc{BFVD} restricted to a fixed value of `i` (used for Section 5 hardness and Section 6
kernelization). -/
def BFVDFixed (i : ℕ) : Set BFVDInstance :=
  { x | x.i = i ∧ x ∈ BFVD }

/-- \textsc{BFVD} restricted to `2 ≤ i` (used for Section 4 and Section 6). -/
def BFVDGe2 : Set BFVDInstance :=
  { x | 2 ≤ x.i ∧ x ∈ BFVD }

/-- An instance `(graph, k, r)` of **Bounded-Degree Deletion** (\textsc{BDD}). -/
@[ext]
structure BDDInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- The deletion budget `k`. -/
  k : ℕ
  /-- The maximum allowed degree `r`. -/
  r : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BDDInstance` as `(graph, k, r)` with `k, r` in binary. -/
enc_structure encBDD : BDDInstance where
  graph : encGraph,
  k : encNat,
  r : encNat

/-- The decision problem **Bounded-Degree Deletion** (\textsc{BDD}). -/
def BDD : Set BDDInstance :=
  { x | HasBDDSolution x.graph.induced x.r x.k }

/-- An instance `(graph, k, r, weights)` of **Weighted Bounded-Degree Deletion** (\textsc{WBDD}),
where vertex `v` receives weight `colorOf graph weights v`. -/
@[ext]
structure WBDDInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- The deletion budget `k`. -/
  k : ℕ
  /-- The degree-plus-weight threshold `r`. -/
  r : ℕ
  /-- Vertex weights parallel to `graph.vertices` (read via `Cslib.Complexity.colorOf`). -/
  weights : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `WBDDInstance` as `(graph, k, r, weights)`. -/
enc_structure encWBDD : WBDDInstance where
  graph : encGraph,
  k : encNat,
  r : encNat,
  weights : (encList encNat)

/-- The decision problem **Weighted Bounded-Degree Deletion** (\textsc{WBDD}). -/
def WBDD : Set WBDDInstance :=
  { x | HasWBDDSolution x.graph.induced x.r x.k (fun v => colorOf x.graph x.weights v.1) }

/-- \textsc{WBDD} restricted to a fixed constant threshold `r` (Proposition 21). -/
def WBDDFixed (r : ℕ) : Set WBDDInstance :=
  { x | x.r = r ∧ x ∈ WBDD }

/-- Vertex cover number $\mathrm{vc}(G)$ of an encoded graph `G`, defined via Mathlib's
`SimpleGraph.vertexCoverNum` on `G.induced`. -/
noncomputable def graphVC (G : Graph) : ℕ :=
  G.induced.vertexCoverNum.toNat

/-- Degeneracy $d(G)$ of an encoded graph `G`, defined via `PaperLib`'s `SimpleGraph.degeneracy`
on `G.induced`. -/
noncomputable def graphDegeneracy (G : Graph) : ℕ :=
  G.induced.degeneracy

/-- Feedback vertex number $\mathrm{fvn}(G)$ of an encoded graph `G`, defined via `PaperLib`'s
`SimpleGraph.feedbackVertexNum` on `G.induced`. -/
noncomputable def graphFVN (G : Graph) : ℕ :=
  G.induced.feedbackVertexNum.toNat

/-- Feedback edge number $\mathrm{fen}(G)$ of an encoded graph `G`, defined via `PaperLib`'s
`SimpleGraph.fesNum` on `G.induced`. -/
noncomputable def graphFEN (G : Graph) : ℕ :=
  SimpleGraph.fesNum G.induced

/-- Treedepth $\mathrm{td}(G)$ of an encoded graph `G`, defined via `PaperLib`'s
`SimpleGraph.treedepth` on `G.induced`. -/
noncomputable def graphTD (G : Graph) : ℕ :=
  SimpleGraph.treedepth G.induced

/-- Membership characterization for `BFVD`. -/
theorem mem_BFVD_iff {x : BFVDInstance} :
    x ∈ BFVD ↔ 1 ≤ x.i ∧ x.i ≤ x.j ∧ HasBFVDSolution x.graph.induced x.i x.j x.k :=
  Iff.rfl

/-- Membership characterization for `BFVDPosK`. -/
theorem mem_BFVDPosK_iff {x : BFVDInstance} :
    x ∈ BFVDPosK ↔ 1 ≤ x.k ∧ x ∈ BFVD :=
  Iff.rfl

/-- Membership characterization for `BDD`. -/
theorem mem_BDD_iff {x : BDDInstance} :
    x ∈ BDD ↔ HasBDDSolution x.graph.induced x.r x.k :=
  Iff.rfl

/-- Membership characterization for `WBDD`. -/
theorem mem_WBDD_iff {x : WBDDInstance} :
    x ∈ WBDD ↔ HasWBDDSolution x.graph.induced x.r x.k (fun v => colorOf x.graph x.weights v.1) :=
  Iff.rfl

/-- Membership characterization for `BFVDFixed`. -/
theorem mem_BFVDFixed_iff {i : ℕ} {x : BFVDInstance} :
    x ∈ BFVDFixed i ↔ x.i = i ∧ x ∈ BFVD :=
  Iff.rfl

/-- Membership characterization for `BFVDGe2`. -/
theorem mem_BFVDGe2_iff {x : BFVDInstance} :
    x ∈ BFVDGe2 ↔ 2 ≤ x.i ∧ x ∈ BFVD :=
  Iff.rfl

/-- Membership characterization for `WBDDFixed`. -/
theorem mem_WBDDFixed_iff {r : ℕ} {x : WBDDInstance} :
    x ∈ WBDDFixed r ↔ x.r = r ∧ x ∈ WBDD :=
  Iff.rfl

/-- Value of `graphVC`. -/
theorem graphVC_eq (G : Graph) : graphVC G = G.induced.vertexCoverNum.toNat := by
  exact (rfl : _ = graphVC G).symm

/-- Value of `graphDegeneracy`. -/
theorem graphDegeneracy_eq (G : Graph) : graphDegeneracy G = G.induced.degeneracy := by
  exact (rfl : _ = graphDegeneracy G).symm

/-- Value of `graphFVN`. -/
theorem graphFVN_eq (G : Graph) : graphFVN G = G.induced.feedbackVertexNum.toNat := by
  exact (rfl : _ = graphFVN G).symm

/-- Value of `graphFEN`. -/
theorem graphFEN_eq (G : Graph) : graphFEN G = SimpleGraph.fesNum G.induced := by
  exact (rfl : _ = graphFEN G).symm

/-- Value of `graphTD`. -/
theorem graphTD_eq (G : Graph) : graphTD G = SimpleGraph.treedepth G.induced := by
  exact (rfl : _ = graphTD G).symm

/-- `BDD` embeds directly into `BFVDFixed 1` via `(G, k, r) ↦ (G, k, 1, r + 1)`. -/
theorem bdd_mem_iff_bfvd_one (x : BDDInstance) :
    x ∈ BDD ↔ (⟨x.graph, x.k, 1, x.r + 1⟩ : BFVDInstance) ∈ BFVDFixed 1 := by
  simp only [BDD, BFVDFixed, BFVD, Set.mem_ofPred_eq, true_and, hasBDDSolution_iff_hasBFVDSolution]
  exact ⟨fun h => ⟨le_rfl, Nat.succ_pos _, h⟩, fun h => h.2.2⟩

end Complexity

end Papers.arxiv_2308_00501
