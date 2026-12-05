module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.Network
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alpha-Forests, Alpha-Trees, Conformance, and Extreme-Point Rank Criterion

Formalization of the core definitions and active-constraint characterization from Section 2 of
Brandenberg and Stursberg, *Extremal solutions for Network Flow with Differential Constraints --
A Generalization of Spanning Trees* (`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.edgeInducedGraph`: undirected simple graph on `V` induced by an edge
  subset `S : Finset E`.
- `Papers.arxiv_2308_07396.AlphaForest`, `Papers.arxiv_2308_07396.AlphaForest.size`:
  edge--vertex pair `(E_F, V_F)` and its cardinality `|E_F| + |V_F|`.
- `Papers.arxiv_2308_07396.IsAlphaForest`, `Papers.arxiv_2308_07396.IsAlphaTree`,
  `Papers.arxiv_2308_07396.isAlphaTree_iff_size_eq`,
  `Papers.arxiv_2308_07396.IsAlphaForest.exists_isAlphaTree_superset`: alpha-forests, maximal
  alpha-forests (alpha-trees, characterized by size `|V| - 1`), and edge-only augmentation.
- `Papers.arxiv_2308_07396.ConformsWith`, `Papers.arxiv_2308_07396.IsFMaximal`: conformance of
  an alpha-forest with a differential flow and `f`-maximality.
- `Papers.arxiv_2308_07396.activeEdgeSet`, `Papers.arxiv_2308_07396.activeVertexSet`,
  `Papers.arxiv_2308_07396.activeConstraintMatrix`,
  `Papers.arxiv_2308_07396.mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation`,
  `Papers.arxiv_2308_07396.mem_extremePoints_diffFlowPolytope_iff_active_rank`: extreme-point
  perturbation and full-rank active-constraint characterizations for `Q_f(G)`.

## Source correspondence

Section 2 of `Paper-Flows.tex`:
- `def:dc_ext_forest` and augmentation: `edgeInducedGraph`, `AlphaForest`, `IsAlphaForest`,
  `IsAlphaTree`, `isAlphaTree_iff_size_eq`, `IsAlphaForest.exists_isAlphaTree_superset`.
- `def:conformance`: `ConformsWith`, `IsFMaximal`.
- Extreme-point characterizations (`rem:f_extremal_g_zero` and rank criterion): `activeEdgeSet`,
  `activeVertexSet`, `mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation`,
  `mem_extremePoints_diffFlowPolytope_iff_active_rank`.

## Formalization notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 1. Edge-Induced Subgraphs, Alpha-Forests, Alpha-Trees, and Conformance -/

section AlphaForestDefs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Undirected simple graph on `V` formed by the edges in `S : Finset E`. -/
def edgeInducedGraph (G : Network V E) (S : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ S, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem edgeInducedGraph_def (G : Network V E) (S : Finset E) :
    edgeInducedGraph G S =
      { Adj := fun u v ↦
          u ≠ v ∧ ∃ e ∈ S, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)
        symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem edgeInducedGraph_adj (G : Network V E) (S : Finset E) (u v : V) :
    (edgeInducedGraph G S).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ S, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) :=
  Iff.rfl

instance instDecidableRelEdgeInducedGraphAdj (G : Network V E) (S : Finset E) :
    DecidableRel (edgeInducedGraph G S).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ e ∈ S, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)))

/-- Every edge in `S` induces an adjacency in `edgeInducedGraph G S`. -/
theorem edgeInducedGraph_adj_of_mem (G : Network V E) {S : Finset E} {e : E} (he : e ∈ S) :
    (edgeInducedGraph G S).Adj (G.src e) (G.dst e) :=
  ⟨G.noLoop e, e, he, Or.inl ⟨rfl, rfl⟩⟩

/-- `edgeInducedGraph G S` is a spanning subgraph of `underlyingSimpleGraph G.src G.dst`. -/
theorem edgeInducedGraph_le (G : Network V E) (S : Finset E) :
    edgeInducedGraph G S ≤ underlyingSimpleGraph G.src G.dst :=
  fun _ _ ⟨hne, e, _, h⟩ ↦ ⟨hne, e, h⟩

/-- Monotonicity of `edgeInducedGraph` in the edge subset `S`. -/
theorem edgeInducedGraph_mono (G : Network V E) {S₁ S₂ : Finset E} (h : S₁ ⊆ S₂) :
    edgeInducedGraph G S₁ ≤ edgeInducedGraph G S₂ :=
  fun _ _ ⟨hne, e, he, huv⟩ ↦ ⟨hne, e, h he, huv⟩

/-- On `Finset.univ`, `edgeInducedGraph` equals `underlyingSimpleGraph`. -/
theorem edgeInducedGraph_univ (G : Network V E) :
    edgeInducedGraph G Finset.univ = underlyingSimpleGraph G.src G.dst := by
  ext u v; simp [edgeInducedGraph_adj, underlyingSimpleGraph_adj]

/-- Union of edge subsets corresponds to supremum of edge-induced simple graphs. -/
theorem edgeInducedGraph_union (G : Network V E) (S₁ S₂ : Finset E) :
    edgeInducedGraph G (S₁ ∪ S₂) = edgeInducedGraph G S₁ ⊔ edgeInducedGraph G S₂ := by
  ext u v
  simp only [edgeInducedGraph_adj, SimpleGraph.sup_adj, Finset.mem_union]
  constructor
  · rintro ⟨hne, e, he | he, huv⟩
    · exact Or.inl ⟨hne, e, he, huv⟩
    · exact Or.inr ⟨hne, e, he, huv⟩
  · rintro (⟨hne, e, he, huv⟩ | ⟨hne, e, he, huv⟩)
    · exact ⟨hne, e, Or.inl he, huv⟩
    · exact ⟨hne, e, Or.inr he, huv⟩

/-- Inserting a single edge adds `SimpleGraph.edge (G.src e) (G.dst e)`. -/
theorem edgeInducedGraph_insert (G : Network V E) (S : Finset E) (e : E) :
    edgeInducedGraph G (insert e S) =
      edgeInducedGraph G S ⊔ SimpleGraph.edge (G.src e) (G.dst e) := by
  ext u v
  simp only [edgeInducedGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj, Finset.mem_insert]
  constructor
  · rintro ⟨hne, e', rfl | he', huv⟩
    · refine Or.inr ⟨?_, hne⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact ⟨rfl, rfl⟩
    · exact Or.inl ⟨hne, e', he', huv⟩
  · rintro (⟨hne, e', he', huv⟩ | ⟨huv, hne⟩)
    · exact ⟨hne, e', Or.inr he', huv⟩
    · refine ⟨hne, e, Or.inl rfl, ?_⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact ⟨rfl, rfl⟩

/-- Acyclicity of `edgeInducedGraph G S` means it contains no cycle walk. -/
theorem isAcyclic_edgeInducedGraph_iff (G : Network V E) (S : Finset E) :
    (edgeInducedGraph G S).IsAcyclic ↔
      ∀ ⦃v : V⦄ (c : (edgeInducedGraph G S).Walk v v), ¬c.IsCycle :=
  SimpleGraph.isAcyclic_iff_forall_not_isCycle

private lemma endpointPair_injective (G : Network V E) :
    Function.Injective (fun e : E ↦ s(G.src e, G.dst e)) := fun e₁ e₂ h ↦
  G.antiSymm e₁ e₂ (Sym2.eq_iff.mp h)

/-- The edge set of `edgeInducedGraph G S` is the image of `S` under `e ↦ s(G.src e, G.dst e)`. -/
theorem edgeSet_edgeInducedGraph (G : Network V E) (S : Finset E) :
    (edgeInducedGraph G S).edgeSet = (fun e : E ↦ s(G.src e, G.dst e)) '' (S : Set E) := by
  ext x
  induction x using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, edgeInducedGraph_adj, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨e, he, rfl⟩
      · exact ⟨e, he, Sym2.eq_swap⟩
    · rintro ⟨e, he, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ h2 ▸ G.noLoop e, e, he, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨h1 ▸ h2 ▸ (G.noLoop e).symm, e, he, Or.inr ⟨h1, h2⟩⟩

/-- The number of edges of `edgeInducedGraph G S` equals `S.card`. -/
theorem ncard_edgeSet_edgeInducedGraph (G : Network V E) (S : Finset E) :
    (edgeInducedGraph G S).edgeSet.ncard = S.card := by
  rw [edgeSet_edgeInducedGraph, Set.ncard_image_of_injective _ (endpointPair_injective G),
    Set.ncard_coe_finset]

/-- An acyclic `edgeInducedGraph G S` satisfies `S.card + #ConnectedComponent = |V|`. -/
theorem card_add_card_connectedComponent_of_isAcyclic (G : Network V E) {S : Finset E}
    (hacyc : (edgeInducedGraph G S).IsAcyclic) :
    S.card + Fintype.card (edgeInducedGraph G S).ConnectedComponent = Fintype.card V := by
  have h := hacyc.ncard_edgeSet_add_card_connectedComponent
  rwa [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h

end AlphaForestDefs

/-- Pair `F = (E_F, V_F)` of an active edge subset `E_F ⊆ E` and active vertex subset `V_F ⊆ V`.
-/
@[ext]
structure AlphaForest (V E : Type*) where
  /-- Set of active edges `E_F ⊆ E`. -/
  edgeSet : Finset E
  /-- Set of active vertices `V_F ⊆ V`. -/
  vertexSet : Finset V

namespace AlphaForest

/-- Size `|F| := |E_F| + |V_F|` of an alpha-forest. -/
def size {V E : Type*} (F : AlphaForest V E) : ℕ :=
  F.edgeSet.card + F.vertexSet.card

theorem size_def {V E : Type*} (F : AlphaForest V E) :
    F.size = F.edgeSet.card + F.vertexSet.card := rfl

end AlphaForest

section AlphaTreesAndConformance

/-- Disjoint union of `F.edgeSet` and an injective edge image of `F.vertexSet` has cardinality
`F.size`. -/
theorem card_union_image_eq_size {V E : Type*} [DecidableEq E] {F : AlphaForest V E}
    {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hdisj : ∀ v : F.vertexSet, α v ∉ F.edgeSet) :
    (F.edgeSet ∪ Finset.univ.image α).card = F.size := by
  have hdj : Disjoint F.edgeSet (Finset.univ.image α) := by
    rw [Finset.disjoint_right]
    rintro e he
    rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
    exact hdisj v
  rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_coe, AlphaForest.size_def]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `F = (E_F, V_F)` is an alpha-forest in `G` if there exists an injective vertex-orientation map
`α : V_F → E \ E_F` assigning each active vertex to an incident edge such that `E_F ∪ α(V_F)`
contains no undirected cycle. -/
def IsAlphaForest (G : Network V E) (F : AlphaForest V E) : Prop :=
  ∃ α : F.vertexSet → E,
    Function.Injective α ∧
    (∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1)) ∧
    (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic

theorem isAlphaForest_def (G : Network V E) (F : AlphaForest V E) :
    IsAlphaForest G F ↔
      ∃ α : F.vertexSet → E,
        Function.Injective α ∧
        (∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1)) ∧
        (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic := Iff.rfl

@[simp, grind =]
theorem isAlphaForest_iff (G : Network V E) (F : AlphaForest V E) :
    IsAlphaForest G F ↔
      ∃ α : F.vertexSet → E,
        Function.Injective α ∧
        (∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1)) ∧
        (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic := Iff.rfl

/-- Every alpha-forest in `G` has size at most `|V| - 1`. -/
theorem IsAlphaForest.size_le_card_sub_one {G : Network V E} {F : AlphaForest V E}
    (hF : IsAlphaForest G F) : F.size ≤ Fintype.card V - 1 := by
  rcases hF with ⟨α, hinj, hinc, hacyc⟩
  have : Nonempty V := G.nonempty_vertex
  have hle := hacyc.ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card,
    card_union_image_eq_size hinj (fun v ↦ (hinc v).1)] at hle
  omega

/-- Every weakly connected network `G` admits an alpha-forest of size `|V| - 1` with empty
vertex set. -/
theorem exists_spanning_alphaForest (G : Network V E) :
    ∃ F : AlphaForest V E, IsAlphaForest G F ∧ F.size = Fintype.card V - 1 := by
  classical
  obtain ⟨T, hTle, hT⟩ := G.weaklyConnected.exists_isTree_le
  let E_T : Finset E := Finset.univ.filter fun e ↦ s(G.src e, G.dst e) ∈ T.edgeSet
  have hEq : edgeInducedGraph G E_T = T := by
    ext u v
    simp only [edgeInducedGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and, E_T,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact he
      · exact he.symm
    · intro huv
      obtain ⟨hne, e, he⟩ := (underlyingSimpleGraph_adj G.src G.dst u v).mp (hTle huv)
      refine ⟨hne, e, ?_, he⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
  let F : AlphaForest V E := ⟨E_T, ∅⟩
  have hF : IsAlphaForest G F := by
    refine ⟨fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim, ?_⟩
    have himg : (Finset.univ.image (fun v : F.vertexSet ↦
        ((Finset.notMem_empty v.1 v.2).elim : E))) = ∅ := by
      ext e; simp [F]
    rw [show F.edgeSet = E_T from rfl, himg, Finset.union_empty, hEq]
    exact hT.isAcyclic
  have hcard : E_T.card + 1 = Fintype.card V := by
    have ht := hT.ncard_edgeSet_add_one
    rwa [← hEq, ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card] at ht
  refine ⟨F, hF, ?_⟩
  simp only [AlphaForest.size_def, F, Finset.card_empty, add_zero]
  omega

/-- A maximal alpha-forest is called an alpha-tree. -/
def IsAlphaTree (G : Network V E) (F : AlphaForest V E) : Prop :=
  IsAlphaForest G F ∧ ∀ F' : AlphaForest V E, IsAlphaForest G F' → F'.size ≤ F.size

theorem isAlphaTree_def (G : Network V E) (F : AlphaForest V E) :
    IsAlphaTree G F ↔
      IsAlphaForest G F ∧ ∀ F' : AlphaForest V E, IsAlphaForest G F' → F'.size ≤ F.size := Iff.rfl

@[simp, grind =]
theorem isAlphaTree_iff (G : Network V E) (F : AlphaForest V E) :
    IsAlphaTree G F ↔
      IsAlphaForest G F ∧ ∀ F' : AlphaForest V E, IsAlphaForest G F' → F'.size ≤ F.size := Iff.rfl

/-- An alpha-forest in a weakly connected network is an alpha-tree iff its size is `|V| - 1`. -/
theorem isAlphaTree_iff_size_eq (G : Network V E) (F : AlphaForest V E) :
    IsAlphaTree G F ↔ IsAlphaForest G F ∧ F.size = Fintype.card V - 1 := by
  have : Nonempty V := G.nonempty_vertex
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨F₀, hF₀, hsz₀⟩ := exists_spanning_alphaForest G
    have hle := hF.size_le_card_sub_one
    have hge := hmax F₀ hF₀
    exact ⟨hF, le_antisymm hle (hsz₀ ▸ hge)⟩
  · rintro ⟨hF, hsz⟩
    exact ⟨hF, fun F' hF' ↦ hsz ▸ hF'.size_le_card_sub_one⟩

private lemma exists_edge_aug_of_size_lt {G : Network V E} {F F' : AlphaForest V E}
    (hF : IsAlphaForest G F) (hF' : IsAlphaForest G F') (hlt : F.size < F'.size) :
    ∃ e : E, e ∉ F.edgeSet ∧ IsAlphaForest G ⟨insert e F.edgeSet, F.vertexSet⟩ := by
  rcases hF with ⟨α, hinj, hinc, hacyc⟩
  rcases hF' with ⟨α', hinj', hinc', hacyc'⟩
  set S := F.edgeSet ∪ Finset.univ.image α
  set S' := F'.edgeSet ∪ Finset.univ.image α'
  have hS : S.card = F.size := card_union_image_eq_size hinj (fun v ↦ (hinc v).1)
  have hS' : S'.card = F'.size := card_union_image_eq_size hinj' (fun v ↦ (hinc' v).1)
  have hcS := card_add_card_connectedComponent_of_isAcyclic G hacyc
  have hcS' := card_add_card_connectedComponent_of_isAcyclic G hacyc'
  have hclt : Fintype.card (edgeInducedGraph G S').ConnectedComponent <
      Fintype.card (edgeInducedGraph G S).ConnectedComponent := by omega
  have hex : ∃ e ∈ S', ¬ (edgeInducedGraph G S).Reachable (G.src e) (G.dst e) := by
    by_contra hall
    push Not at hall
    have hreach : ∀ u v : V, (edgeInducedGraph G S').Reachable u v →
        (edgeInducedGraph G S).Reachable u v := by
      intro u v ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons a b c hab _ ih =>
        rcases hab with ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hall e he).trans ih
        · exact (hall e he).symm.trans ih
    let φ : (edgeInducedGraph G S').ConnectedComponent →
        (edgeInducedGraph G S).ConnectedComponent :=
      Quot.lift (fun v ↦ (edgeInducedGraph G S).connectedComponentMk v)
        fun _ _ huv ↦ SimpleGraph.ConnectedComponent.sound (hreach _ _ huv)
    have hsurj : Function.Surjective φ := fun c ↦ by
      rcases c.exists_rep with ⟨v, rfl⟩
      exact ⟨(edgeInducedGraph G S').connectedComponentMk v, rfl⟩
    have hle := Fintype.card_le_of_surjective φ hsurj
    omega
  rcases hex with ⟨e, _, hnotreach⟩
  have heS : e ∉ S := fun he ↦ hnotreach (edgeInducedGraph_adj_of_mem G he).reachable
  have heF : e ∉ F.edgeSet := fun he ↦ heS (Finset.mem_union_left _ he)
  have heimg : e ∉ Finset.univ.image α := fun he ↦ heS (Finset.mem_union_right _ he)
  refine ⟨e, heF, α, hinj, fun v ↦ ⟨?_, (hinc v).2⟩, ?_⟩
  · simp only [Finset.mem_insert, not_or]
    refine ⟨fun heq ↦ heimg ?_, (hinc v).1⟩
    rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  · rw [show insert e F.edgeSet ∪ Finset.univ.image α = insert e S from Finset.insert_union _ _ _,
      edgeInducedGraph_insert]
    exact hacyc.sup_edge_of_not_reachable hnotreach

/-- Every alpha-forest extends to an alpha-tree by adding edges while keeping `vertexSet` fixed. -/
theorem IsAlphaForest.exists_isAlphaTree_superset {G : Network V E} {F : AlphaForest V E}
    (hF : IsAlphaForest G F) :
    ∃ F' : AlphaForest V E,
      IsAlphaTree G F' ∧ F.edgeSet ⊆ F'.edgeSet ∧ F'.vertexSet = F.vertexSet := by
  suffices h : ∀ k : ℕ, ∀ F₀ : AlphaForest V E, IsAlphaForest G F₀ →
      Fintype.card V - 1 - F₀.size = k →
      ∃ F' : AlphaForest V E, IsAlphaTree G F' ∧ F₀.edgeSet ⊆ F'.edgeSet ∧
        F'.vertexSet = F₀.vertexSet from h (Fintype.card V - 1 - F.size) F hF rfl
  intro k
  induction k with
  | zero =>
    intro F₀ hF₀ hk
    have hle := hF₀.size_le_card_sub_one
    exact ⟨F₀, (isAlphaTree_iff_size_eq G F₀).mpr ⟨hF₀, by omega⟩, Finset.Subset.rfl, rfl⟩
  | succ k ih =>
    intro F₀ hF₀ hk
    have hlt : F₀.size < Fintype.card V - 1 := by omega
    obtain ⟨F_T, hFT, hszT⟩ := exists_spanning_alphaForest G
    obtain ⟨e, he, hF₁⟩ := exists_edge_aug_of_size_lt hF₀ hFT (hszT ▸ hlt)
    let F₁ : AlphaForest V E := ⟨insert e F₀.edgeSet, F₀.vertexSet⟩
    have hsz₁ : F₁.size = F₀.size + 1 := by
      simp only [AlphaForest.size_def, F₁, Finset.card_insert_of_notMem he]; omega
    obtain ⟨F', hFT', hsub, hv⟩ := ih F₁ hF₁ (by omega)
    exact ⟨F', hFT', (Finset.subset_insert e F₀.edgeSet).trans hsub, hv⟩

/-- An alpha-forest `F` conforms with `f` if every edge in `F.edgeSet` is tight at its lower or
upper capacity bound and every vertex in `F.vertexSet` is tight at its lower or upper balance
bound. -/
def ConformsWith (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) : Prop :=
  (∀ e ∈ F.edgeSet, (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal)) ∧
  (∀ v ∈ F.vertexSet,
    ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
    ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal))

theorem conformsWith_def (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) :
    ConformsWith G F f ↔
      (∀ e ∈ F.edgeSet,
        (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal)) ∧
      (∀ v ∈ F.vertexSet,
        ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
        ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal)) := Iff.rfl

@[simp, grind =]
theorem conformsWith_iff (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) :
    ConformsWith G F f ↔
      (∀ e ∈ F.edgeSet,
        (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal)) ∧
      (∀ v ∈ F.vertexSet,
        ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
        ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal)) := Iff.rfl

/-- An alpha-forest `F` is `f`-maximal if it conforms with `f` and has maximum size among all
alpha-forests conforming with `f`. -/
def IsFMaximal (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) : Prop :=
  IsAlphaForest G F ∧ ConformsWith G F f ∧
    ∀ F' : AlphaForest V E, IsAlphaForest G F' → ConformsWith G F' f → F'.size ≤ F.size

theorem isFMaximal_def (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) :
    IsFMaximal G F f ↔
      IsAlphaForest G F ∧ ConformsWith G F f ∧
        ∀ F' : AlphaForest V E, IsAlphaForest G F' → ConformsWith G F' f → F'.size ≤ F.size :=
  Iff.rfl

@[simp, grind =]
theorem isFMaximal_iff (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) :
    IsFMaximal G F f ↔
      IsAlphaForest G F ∧ ConformsWith G F f ∧
        ∀ F' : AlphaForest V E, IsAlphaForest G F' → ConformsWith G F' f → F'.size ≤ F.size :=
  Iff.rfl

end AlphaTreesAndConformance

/-! ### 2. Extreme Points and Active-Constraint Rank Equivalence -/

section ExtremePointsAndRank

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Set of edges whose capacity constraint (`f⁻` or `f⁺`) is binding at `f`. -/
noncomputable def activeEdgeSet (G : Network V E) (f : E → ℝ) : Finset E :=
  @Finset.filter E
    (fun e ↦ (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal))
    (Classical.decPred _) Finset.univ

theorem activeEdgeSet_def (G : Network V E) (f : E → ℝ) :
    activeEdgeSet G f =
      @Finset.filter E
        (fun e ↦ (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_activeEdgeSet_iff (G : Network V E) (f : E → ℝ) (e : E) :
    e ∈ activeEdgeSet G f ↔
      (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal) := by
  rw [activeEdgeSet_def]
  exact (@Finset.mem_filter E _ (Classical.decPred _) Finset.univ e).trans
    (and_iff_right (Finset.mem_univ e))

/-- Set of vertices whose relaxed flow-conservation constraint (`p⁻` or `p⁺`) is binding at `f`. -/
noncomputable def activeVertexSet (G : Network V E) (f : E → ℝ) : Finset V :=
  @Finset.filter V
    (fun v ↦
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal))
    (Classical.decPred _) Finset.univ

theorem activeVertexSet_def (G : Network V E) (f : E → ℝ) :
    activeVertexSet G f =
      @Finset.filter V
        (fun v ↦
          ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
          ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_activeVertexSet_iff (G : Network V E) (f : E → ℝ) (v : V) :
    v ∈ activeVertexSet G f ↔
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal) := by
  rw [activeVertexSet_def]
  exact (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).trans
    (and_iff_right (Finset.mem_univ v))

/-- Conformance with `f` is equivalent to inclusion in `activeEdgeSet` and `activeVertexSet`. -/
theorem conformsWith_iff_subset_active (G : Network V E) (F : AlphaForest V E) (f : E → ℝ) :
    ConformsWith G F f ↔ F.edgeSet ⊆ activeEdgeSet G f ∧ F.vertexSet ⊆ activeVertexSet G f := by
  simp only [conformsWith_iff, Finset.subset_iff, mem_activeEdgeSet_iff, mem_activeVertexSet_iff]

/-- Stacked active-constraint matrix combining rows `(Bᵀ)_{E*}` and `(A Bᵀ)_{V*}`. -/
def activeConstraintMatrix (G : Network V E) (E_act : Finset E) (V_act : Finset V) :
    Matrix (E_act ⊕ V_act) V ℝ :=
  Matrix.fromRows
    ((G.elasticityMatrixᵀ).submatrix (fun e : E_act ↦ e.1) id)
    (G.nodalAdmittanceMatrix.submatrix (fun v : V_act ↦ v.1) id)

theorem activeConstraintMatrix_def (G : Network V E) (E_act : Finset E) (V_act : Finset V) :
    activeConstraintMatrix G E_act V_act =
      Matrix.fromRows
        ((G.elasticityMatrixᵀ).submatrix (fun e : E_act ↦ e.1) id)
        (G.nodalAdmittanceMatrix.submatrix (fun v : V_act ↦ v.1) id) := rfl

@[simp, grind =]
theorem activeConstraintMatrix_apply_inl (G : Network V E) (E_act : Finset E) (V_act : Finset V)
    (e : E_act) (v : V) :
    activeConstraintMatrix G E_act V_act (Sum.inl e) v = G.elasticityMatrixᵀ e.1 v := rfl

@[simp, grind =]
theorem activeConstraintMatrix_apply_inr (G : Network V E) (E_act : Finset E) (V_act : Finset V)
    (v : V_act) (w : V) :
    activeConstraintMatrix G E_act V_act (Sum.inr v) w = G.nodalAdmittanceMatrix v.1 w := rfl

private lemma activeConstraintMatrix_mulVec_const (G : Network V E) (E_act : Finset E)
    (V_act : Finset V) (c : ℝ) :
    activeConstraintMatrix G E_act V_act *ᵥ (fun _ ↦ c) = 0 := by
  rw [activeConstraintMatrix_def, Matrix.fromRows_mulVec]
  ext x
  rcases x with e | v
  · simp only [Sum.elim_inl, Pi.zero_apply]
    change (G.elasticityMatrixᵀ *ᵥ fun _ ↦ c) e.1 = 0
    have hconst : ∃ k : ℝ, (fun _ : V ↦ c) = fun _ ↦ k := ⟨c, rfl⟩
    have hc : G.elasticityMatrixᵀ *ᵥ (fun _ ↦ c) = 0 :=
      ((G.kernel_equivalence (fun _ ↦ c)).out 4 2).mp hconst
    exact congrFun hc e.1
  · simp only [Sum.elim_inr, Pi.zero_apply]
    change (G.nodalAdmittanceMatrix *ᵥ fun _ ↦ c) v.1 = 0
    have hconst : ∃ k : ℝ, (fun _ : V ↦ c) = fun _ ↦ k := ⟨c, rfl⟩
    have hc : (G.incidenceMatrix * G.elasticityMatrixᵀ) *ᵥ (fun _ ↦ c) = 0 :=
      ((G.kernel_equivalence (fun _ ↦ c)).out 4 3).mp hconst
    exact congrFun hc v.1

/-- Any matrix `N` annihilating constant vectors has rank at most `|V'| - 1`, with equality iff
every vector in `ker N` is constant. -/
theorem rank_le_and_eq_iff_ker_const {V' W : Type*} [Fintype V'] [Finite W]
    (N : Matrix W V' ℝ) (hconst : ∀ c : ℝ, N *ᵥ (fun _ ↦ c) = 0) (hne : Nonempty V') :
    N.rank ≤ Fintype.card V' - 1 ∧
      (N.rank = Fintype.card V' - 1 ↔
        ∀ ψ : V' → ℝ, N *ᵥ ψ = 0 → ∃ c : ℝ, ψ = fun _ ↦ c) := by
  let _ : Fintype W := Fintype.ofFinite W
  let constMap : ℝ →ₗ[ℝ] (V' → ℝ) :=
    { toFun := fun c _ ↦ c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective constMap := fun c₁ c₂ hc ↦ congrFun hc hne.some
  have hdim : Module.finrank ℝ (LinearMap.range constMap) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have hle : LinearMap.range constMap ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨c, rfl⟩; exact hconst c
  have h1 : 1 ≤ Module.finrank ℝ (LinearMap.ker N.mulVecLin) :=
    hdim ▸ Submodule.finrank_mono hle
  have hrn := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ] at hrn
  change N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) = Fintype.card V' at hrn
  have hV : 1 ≤ Fintype.card V' := Fintype.card_pos
  refine ⟨by omega, ⟨fun hr ψ hψ ↦ ?_, fun hker ↦ ?_⟩⟩
  · have hker1 : Module.finrank ℝ (LinearMap.ker N.mulVecLin) = 1 := by omega
    have hkerEq : LinearMap.range constMap = LinearMap.ker N.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hker1])
    have hmem : ψ ∈ LinearMap.range constMap := hkerEq ▸ hψ
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · have hkerEq : LinearMap.ker N.mulVecLin = LinearMap.range constMap :=
      le_antisymm (fun ψ hψ ↦ by obtain ⟨c, hc⟩ := hker ψ hψ; exact ⟨c, hc.symm⟩) hle
    rw [hkerEq, hdim] at hrn; omega

/-- `activeConstraintMatrix` always has rank at most `|V| - 1`. -/
theorem activeConstraintMatrix_rank_le (G : Network V E) (E_act : Finset E) (V_act : Finset V) :
    (activeConstraintMatrix G E_act V_act).rank ≤ Fintype.card V - 1 :=
  (rank_le_and_eq_iff_ker_const (activeConstraintMatrix G E_act V_act)
    (activeConstraintMatrix_mulVec_const G E_act V_act) G.nonempty_vertex).1

/-- `activeConstraintMatrix` has rank `|V| - 1` iff every `ψ` in its kernel satisfies
`Bᵀ *ᵥ ψ = 0`. -/
theorem activeConstraintMatrix_rank_eq_iff_ker_const (G : Network V E) (E_act : Finset E)
    (V_act : Finset V) :
    (activeConstraintMatrix G E_act V_act).rank = Fintype.card V - 1 ↔
      ∀ ψ : V → ℝ, activeConstraintMatrix G E_act V_act *ᵥ ψ = 0 →
        G.elasticityMatrixᵀ *ᵥ ψ = 0 := by
  have h := (rank_le_and_eq_iff_ker_const (activeConstraintMatrix G E_act V_act)
    (activeConstraintMatrix_mulVec_const G E_act V_act) G.nonempty_vertex).2
  rw [h]
  constructor
  · intro hk ψ hψ
    exact ((G.kernel_equivalence ψ).out 4 2).mp (hk ψ hψ)
  · intro hk ψ hψ
    exact ((G.kernel_equivalence ψ).out 2 4).mp (hk ψ hψ)

/-- A feasible differential flow `f` fails to be extreme in `Q_f(G)` iff there exists a nonzero
differential flow `g` such that `f ± g ∈ Q_f(G)`. -/
theorem not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation (G : Network V E)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) :
    f ∉ Set.extremePoints ℝ G.diffFlowPolytope ↔
      ∃ g : E → ℝ, g ≠ 0 ∧ G.IsDiffFlow g ∧
        f + g ∈ G.diffFlowPolytope ∧ f - g ∈ G.diffFlowPolytope := by
  constructor
  · intro hnot
    rw [mem_extremePoints] at hnot
    push Not at hnot
    obtain ⟨f₁, hf₁, f₂, hf₂, ⟨a, b, ha, hb, hab, hcomb⟩, hne⟩ := hnot hf
    have h12 : f₁ ≠ f₂ := by
      rintro rfl
      rw [← add_smul, hab, one_smul] at hcomb
      exact hne hcomb hcomb
    set ε : ℝ := min a b
    have hε_pos : 0 < ε := lt_min ha hb
    set g : E → ℝ := ε • (f₁ - f₂)
    have hg0 : g ≠ 0 := fun h0 ↦
      h12 (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hε_pos.ne'))
    have hgdiff : G.IsDiffFlow g := by
      rcases (Network.mem_diffFlowPolytope_iff G f₁).mp hf₁ with ⟨⟨φ₁, hφ₁⟩, _⟩
      rcases (Network.mem_diffFlowPolytope_iff G f₂).mp hf₂ with ⟨⟨φ₂, hφ₂⟩, _⟩
      rw [Network.isDiffFlow_iff_exists_elasticity_mulVec]
      exact ⟨ε • (φ₁ - φ₂), by rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hφ₁, hφ₂]⟩
    have hf_sub₁ : f₁ - f = b • (f₁ - f₂) := by
      calc f₁ - f = (a + b) • f₁ - (a • f₁ + b • f₂) := by rw [hab, one_smul, hcomb]
        _ = b • (f₁ - f₂) := by ext e; simp; ring
    have hf_sub₂ : f₂ - f = -(a • (f₁ - f₂)) := by
      calc f₂ - f = (a + b) • f₂ - (a • f₁ + b • f₂) := by rw [hab, one_smul, hcomb]
        _ = -(a • (f₁ - f₂)) := by ext e; simp; ring
    have hfg_plus : f + g ∈ G.diffFlowPolytope := by
      have hrepr : f + g = (1 - ε / b) • f + (ε / b) • f₁ := by
        ext e
        have hb0 : b ≠ 0 := hb.ne'
        have he := congrFun hf_sub₁ e
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
        simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc f e + ε * (f₁ e - f₂ e)
            = (1 - ε / b) * f e + (ε / b) * (f e + b * (f₁ e - f₂ e)) := by
                field_simp [hb0]; ring
          _ = (1 - ε / b) * f e + (ε / b) * f₁ e := by rw [← he]; ring
      rw [hrepr]
      have h1 : 0 ≤ 1 - ε / b := sub_nonneg.mpr ((div_le_one hb).mpr (min_le_right _ _))
      exact G.convex_diffFlowPolytope hf hf₁ h1 (div_nonneg hε_pos.le hb.le) (by ring)
    have hfg_minus : f - g ∈ G.diffFlowPolytope := by
      have hrepr : f - g = (1 - ε / a) • f + (ε / a) • f₂ := by
        ext e
        have ha0 : a ≠ 0 := ha.ne'
        have he := congrFun hf_sub₂ e
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at he
        simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        calc f e - ε * (f₁ e - f₂ e)
            = (1 - ε / a) * f e + (ε / a) * (f e - a * (f₁ e - f₂ e)) := by
                field_simp [ha0]; ring
          _ = (1 - ε / a) * f e + (ε / a) * f₂ e := by
                have h2 : f e - a * (f₁ e - f₂ e) = f₂ e := by linarith
                rw [h2]
      rw [hrepr]
      have h1 : 0 ≤ 1 - ε / a := sub_nonneg.mpr ((div_le_one ha).mpr (min_le_left _ _))
      exact G.convex_diffFlowPolytope hf hf₂ h1 (div_nonneg hε_pos.le ha.le) (by ring)
    exact ⟨g, hg0, hgdiff, hfg_plus, hfg_minus⟩
  · rintro ⟨g, hg0, _, hplus, hminus⟩ hmem
    have hopen : f ∈ openSegment ℝ (f + g) (f - g) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext e; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
    have heq := (mem_extremePoints_iff_left.mp hmem).2 (f + g) hplus (f - g) hminus hopen
    exact hg0 (funext fun e ↦ by
      have he := congrFun heq e; simp only [Pi.add_apply] at he; exact add_eq_left.mp he)

/-- Negated form of `not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation`. -/
theorem mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation (G : Network V E)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope ↔
      ¬ ∃ g : E → ℝ, g ≠ 0 ∧ G.IsDiffFlow g ∧
        f + g ∈ G.diffFlowPolytope ∧ f - g ∈ G.diffFlowPolytope := by
  rw [← not_iff_not, not_not]
  exact not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation G hf

private lemma squeeze_eq_zero_of_bounds {l : WithBot ℝ} {u : WithTop ℝ} {x y : ℝ}
    (hplus_lo : (l : EReal) ≤ ((x + y : ℝ) : EReal))
    (hplus_hi : ((x + y : ℝ) : EReal) ≤ (u : EReal))
    (hminus_lo : (l : EReal) ≤ ((x - y : ℝ) : EReal))
    (hminus_hi : ((x - y : ℝ) : EReal) ≤ (u : EReal))
    (htight : (x : EReal) = (l : EReal) ∨ (x : EReal) = (u : EReal)) : y = 0 := by
  rcases htight with hlo | hhi
  · cases l with
    | bot => simp at hlo
    | coe l₀ =>
      simp only [withBotToEReal_coe, EReal.coe_eq_coe_iff] at hlo
      simp only [withBotToEReal_coe, EReal.coe_le_coe_iff] at hplus_lo hminus_lo
      linarith
  · cases u with
    | top => simp at hhi
    | coe u₀ =>
      simp only [withTopToEReal_coe, EReal.coe_eq_coe_iff] at hhi
      simp only [withTopToEReal_coe, EReal.coe_le_coe_iff] at hplus_hi hminus_hi
      linarith

/-- Any symmetric feasible perturbation `f ± g ∈ Q_f(G)` vanishes on every active edge of `f`. -/
theorem perturbation_eq_zero_on_activeEdgeSet (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope)
    {e : E} (he : e ∈ activeEdgeSet G f) : g e = 0 := by
  rw [mem_activeEdgeSet_iff] at he
  rw [Network.mem_diffFlowPolytope_iff] at hplus hminus
  exact squeeze_eq_zero_of_bounds (hplus.2.2 e).1 (hplus.2.2 e).2
    (hminus.2.2 e).1 (hminus.2.2 e).2 he

/-- Any symmetric feasible perturbation `f ± g ∈ Q_f(G)` has zero net nodal balance `(A *ᵥ g) v = 0`
at every active vertex of `f`. -/
theorem perturbation_nodal_eq_zero_on_activeVertexSet (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope)
    {v : V} (hv : v ∈ activeVertexSet G f) : (G.incidenceMatrix *ᵥ g) v = 0 := by
  rw [mem_activeVertexSet_iff] at hv
  rw [Network.mem_diffFlowPolytope_iff] at hplus hminus
  have hp : -(G.incidenceMatrix *ᵥ (f + g)) v =
      -(G.incidenceMatrix *ᵥ f) v + -(G.incidenceMatrix *ᵥ g) v := by
    rw [Matrix.mulVec_add, Pi.add_apply]; ring
  have hm : -(G.incidenceMatrix *ᵥ (f - g)) v =
      -(G.incidenceMatrix *ᵥ f) v - -(G.incidenceMatrix *ᵥ g) v := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
  have hneg := squeeze_eq_zero_of_bounds (hp ▸ (hplus.2.1 v).1) (hp ▸ (hplus.2.1 v).2)
    (hm ▸ (hminus.2.1 v).1) (hm ▸ (hminus.2.1 v).2) hv
  linarith

private lemma slack_margin_of_interval {l : WithBot ℝ} {u : WithTop ℝ} {x d : ℝ}
    (hlo : (l : EReal) ≤ (x : EReal)) (hhi : (x : EReal) ≤ (u : EReal))
    (hzero : ((x : EReal) = (l : EReal) ∨ (x : EReal) = (u : EReal)) → d = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ δ → (l : EReal) ≤ ((x + s * d : ℝ) : EReal) ∧
      ((x + s * d : ℝ) : EReal) ≤ (u : EReal) := by
  by_cases htight : (x : EReal) = (l : EReal) ∨ (x : EReal) = (u : EReal)
  · exact ⟨1, one_pos, fun s _ ↦ by rw [hzero htight, mul_zero, add_zero]; exact ⟨hlo, hhi⟩⟩
  · push Not at htight
    have hlo' : (l : EReal) < (x : EReal) := lt_of_le_of_ne hlo htight.1.symm
    have hhi' : (x : EReal) < (u : EReal) := lt_of_le_of_ne hhi htight.2
    have hL : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ t : ℝ, |t| ≤ δ₁ → (l : EReal) ≤ ((x + t : ℝ) : EReal) := by
      cases l with
      | bot => exact ⟨1, one_pos, fun _ _ ↦ bot_le⟩
      | coe l₀ =>
        simp only [withBotToEReal_coe, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff] at hlo' ⊢
        exact ⟨x - l₀, sub_pos.mpr hlo', fun t ht ↦ by linarith [(abs_le.mp ht).1]⟩
    have hU : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ t : ℝ, |t| ≤ δ₂ → ((x + t : ℝ) : EReal) ≤ (u : EReal) := by
      cases u with
      | top => exact ⟨1, one_pos, fun _ _ ↦ le_top⟩
      | coe u₀ =>
        simp only [withTopToEReal_coe, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff] at hhi' ⊢
        exact ⟨u₀ - x, sub_pos.mpr hhi', fun t ht ↦ by linarith [(abs_le.mp ht).2]⟩
    rcases hL with ⟨δ₁, h1, hp1⟩
    rcases hU with ⟨δ₂, h2, hp2⟩
    by_cases hd0 : d = 0
    · exact ⟨1, one_pos, fun s _ ↦ by rw [hd0, mul_zero, add_zero]; exact ⟨hlo, hhi⟩⟩
    · refine ⟨(min δ₁ δ₂) / |d|, div_pos (lt_min h1 h2) (abs_pos.mpr hd0), fun s hs ↦ ?_⟩
      have hbd : |s * d| ≤ min δ₁ δ₂ := by
        rw [abs_mul]
        exact (le_div_iff₀ (abs_pos.mpr hd0)).mp hs
      exact ⟨hp1 _ (hbd.trans (min_le_left _ _)), hp2 _ (hbd.trans (min_le_right _ _))⟩

/-- Extreme points of `Q_f(G)` are characterized by having `|V| - 1` linearly independent active
constraints from `(Bᵀ)_{E_act}` and `(A Bᵀ)_{V_act}`. -/
theorem mem_extremePoints_diffFlowPolytope_iff_active_rank (G : Network V E)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope ↔
      ∃ E_star ⊆ activeEdgeSet G f, ∃ V_star ⊆ activeVertexSet G f,
        E_star.card + V_star.card = Fintype.card V - 1 ∧
        (activeConstraintMatrix G E_star V_star).rank = Fintype.card V - 1 := by
  classical
  constructor
  · intro hext
    let E_act := activeEdgeSet G f
    let V_act := activeVertexSet G f
    let M_act := activeConstraintMatrix G E_act V_act
    have hrank_act : M_act.rank = Fintype.card V - 1 := by
      rw [activeConstraintMatrix_rank_eq_iff_ker_const]
      intro ψ hψ
      by_contra hg0
      set g : E → ℝ := G.elasticityMatrixᵀ *ᵥ ψ
      have he_act : ∀ e ∈ E_act, g e = 0 := fun e he ↦ by
        have hrow := congrFun hψ (Sum.inl ⟨e, he⟩)
        change (activeConstraintMatrix G E_act V_act *ᵥ ψ) (Sum.inl ⟨e, he⟩) = 0 at hrow
        rw [activeConstraintMatrix_def, Matrix.fromRows_mulVec] at hrow
        exact hrow
      have hv_act : ∀ v ∈ V_act, -(G.incidenceMatrix *ᵥ g) v = 0 := fun v hv ↦ by
        have hrow := congrFun hψ (Sum.inr ⟨v, hv⟩)
        change (activeConstraintMatrix G E_act V_act *ᵥ ψ) (Sum.inr ⟨v, hv⟩) = 0 at hrow
        rw [activeConstraintMatrix_def, Matrix.fromRows_mulVec] at hrow
        have hmul : (G.nodalAdmittanceMatrix *ᵥ ψ) v = 0 := hrow
        rw [G.nodalAdmittanceMatrix_def, ← Matrix.mulVec_mulVec] at hmul
        change (G.incidenceMatrix *ᵥ g) v = 0 at hmul
        linarith
      rcases (Network.mem_diffFlowPolytope_iff G f).mp hf with ⟨⟨φ, hφ⟩, hp, hfe⟩
      have hδE : ∀ e : E, ∃ δ : ℝ, 0 < δ ∧
          ∀ s : ℝ, |s| ≤ δ → (G.fLower e : EReal) ≤ ((f e + s * g e : ℝ) : EReal) ∧
            ((f e + s * g e : ℝ) : EReal) ≤ (G.fUpper e : EReal) := fun e ↦
        slack_margin_of_interval (hfe e).1 (hfe e).2 fun h ↦
          he_act e ((mem_activeEdgeSet_iff G f e).mpr h)
      have hδV : ∀ v : V, ∃ δ : ℝ, 0 < δ ∧
          ∀ s : ℝ, |s| ≤ δ →
            (G.pLower v : EReal) ≤
              ((-(G.incidenceMatrix *ᵥ f) v + s * (-(G.incidenceMatrix *ᵥ g) v) : ℝ) : EReal) ∧
            ((-(G.incidenceMatrix *ᵥ f) v + s * (-(G.incidenceMatrix *ᵥ g) v) : ℝ) : EReal) ≤
              (G.pUpper v : EReal) := fun v ↦
        slack_margin_of_interval (hp v).1 (hp v).2 fun h ↦
          hv_act v ((mem_activeVertexSet_iff G f v).mpr h)
      choose δE hδE_pos hδE_bnd using hδE
      choose δV hδV_pos hδV_bnd using hδV
      let S_all : Finset ℝ := insert 1 (Finset.univ.image δE ∪ Finset.univ.image δV)
      set ε := S_all.min' ⟨1, Finset.mem_insert_self _ _⟩
      have hε_pos : 0 < ε := (Finset.lt_min'_iff S_all _).mpr fun d hd ↦ by
        simp only [S_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and] at hd
        rcases hd with rfl | ⟨e, rfl⟩ | ⟨v, rfl⟩
        · exact one_pos
        · exact hδE_pos e
        · exact hδV_pos v
      have hmem_pm : ∀ s : ℝ, |s| ≤ ε → f + s • g ∈ G.diffFlowPolytope := fun s hs ↦ by
        refine ⟨⟨φ + s • ψ, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hφ]⟩,
          fun v ↦ ?_, fun e ↦ ?_⟩
        · have hlin : -(G.incidenceMatrix *ᵥ (f + s • g)) v =
              -(G.incidenceMatrix *ᵥ f) v + s * (-(G.incidenceMatrix *ᵥ g) v) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hlin]
          exact hδV_bnd v s (hs.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))))))
        · exact hδE_bnd e s (hs.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))))))
      have hεg0 : ε • g ≠ 0 := fun h0 ↦ hg0 ((smul_eq_zero.mp h0).resolve_left hε_pos.ne')
      have hminus : f - ε • g ∈ G.diffFlowPolytope := by
        rw [sub_eq_add_neg, ← neg_smul]
        exact hmem_pm (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
      exact ((mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation G hf).mp hext)
        ⟨ε • g, hεg0, ⟨ε • ψ, fun e ↦ by
          have := congrFun (G.elasticityMatrixᵀ.mulVec_smul ε ψ) e
          rw [G.elasticityMatrix_transpose_mulVec_apply] at this
          simpa [g, G.elasticityMatrix_transpose_mulVec_apply] using this.symm⟩,
          hmem_pm ε (by rw [abs_of_pos hε_pos]), hminus⟩
    obtain ⟨κ, a, hainj, hspan, hli⟩ := exists_linearIndependent' ℝ M_act.row
    have : Finite κ := Finite.of_injective a hainj
    have : Fintype κ := Fintype.ofFinite κ
    let E_star : Finset E := E_act.filter fun e ↦ ∃ he, Sum.inl ⟨e, he⟩ ∈ Set.range a
    let V_star : Finset V := V_act.filter fun v ↦ ∃ hv, Sum.inr ⟨v, hv⟩ ∈ Set.range a
    have hEsub : E_star ⊆ E_act := Finset.filter_subset _ _
    have hVsub : V_star ⊆ V_act := Finset.filter_subset _ _
    let inc : E_star ⊕ V_star → E_act ⊕ V_act :=
      Sum.elim (fun e ↦ Sum.inl ⟨e.1, hEsub e.2⟩) (fun v ↦ Sum.inr ⟨v.1, hVsub v.2⟩)
    have hinc_inj : Function.Injective inc := by
      rintro (⟨e₁, he₁⟩ | ⟨v₁, hv₁⟩) (⟨e₂, he₂⟩ | ⟨v₂, hv₂⟩) h
      · simp only [inc, Sum.elim_inl, Sum.inl.injEq, Subtype.mk.injEq] at h
        exact congrArg Sum.inl (Subtype.ext h)
      · cases h
      · cases h
      · simp only [inc, Sum.elim_inr, Sum.inr.injEq, Subtype.mk.injEq] at h
        exact congrArg Sum.inr (Subtype.ext h)
    have hinc_range : Set.range inc = Set.range a := by
      ext x
      constructor
      · rintro ⟨⟨e, he⟩ | ⟨v, hv⟩, rfl⟩
        · obtain ⟨_, _, k, hk⟩ := Finset.mem_filter.mp he
          exact ⟨k, hk⟩
        · obtain ⟨_, _, k, hk⟩ := Finset.mem_filter.mp hv
          exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        cases hk : a k with
        | inl p =>
          refine ⟨Sum.inl ⟨p.1, Finset.mem_filter.mpr ⟨p.2, p.2, k, hk⟩⟩, ?_⟩
          rfl
        | inr p =>
          refine ⟨Sum.inr ⟨p.1, Finset.mem_filter.mpr ⟨p.2, p.2, k, hk⟩⟩, ?_⟩
          rfl
    have hfin_k : Fintype.card κ = Fintype.card V - 1 := by
      rw [← finrank_span_eq_card hli, hspan, ← M_act.rank_eq_finrank_span_row, hrank_act]
    have hcard_eq : E_star.card + V_star.card = Fintype.card V - 1 := by
      have hc : Set.range inc = Set.range a := hinc_range
      have h1 : Fintype.card (E_star ⊕ V_star) = Fintype.card κ := by
        have e1 : (E_star ⊕ V_star) ≃ Set.range inc := Equiv.ofInjective inc hinc_inj
        have e2 : κ ≃ Set.range a := Equiv.ofInjective a hainj
        have e3 : Set.range inc ≃ Set.range a :=
          ⟨fun x ↦ ⟨x.1, hc ▸ x.2⟩, fun y ↦ ⟨y.1, hc.symm ▸ y.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact Fintype.card_congr ((e1.trans e3).trans e2.symm)
      simp only [Fintype.card_sum, Fintype.card_coe] at h1
      omega
    have hrank_star : (activeConstraintMatrix G E_star V_star).rank = Fintype.card V - 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      have hrow_eq : (activeConstraintMatrix G E_star V_star).row = M_act.row ∘ inc := by
        ext x w
        rcases x with ⟨e, he⟩ | ⟨v, hv⟩ <;> simp [M_act, inc]
      have hrange : Set.range (activeConstraintMatrix G E_star V_star).row =
          Set.range (M_act.row ∘ a) := by
        rw [hrow_eq, Set.range_comp, hinc_range, ← Set.range_comp]
      rw [hrange, hspan, ← M_act.rank_eq_finrank_span_row, hrank_act]
    exact ⟨E_star, hEsub, V_star, hVsub, hcard_eq, hrank_star⟩
  · rintro ⟨E_star, hEsub, V_star, hVsub, _, hrank⟩
    rw [mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation G hf]
    rintro ⟨g, hg0, hgdiff, hplus, hminus⟩
    rw [Network.isDiffFlow_iff_exists_elasticity_mulVec] at hgdiff
    rcases hgdiff with ⟨ψ, rfl⟩
    have hMψ : activeConstraintMatrix G E_star V_star *ᵥ ψ = 0 := by
      rw [activeConstraintMatrix_def, Matrix.fromRows_mulVec]
      ext x
      rcases x with e | v
      · exact perturbation_eq_zero_on_activeEdgeSet G hplus hminus (hEsub e.2)
      · change (G.nodalAdmittanceMatrix *ᵥ ψ) v.1 = 0
        rw [G.nodalAdmittanceMatrix_def, ← Matrix.mulVec_mulVec]
        exact perturbation_nodal_eq_zero_on_activeVertexSet G hplus hminus (hVsub v.2)
    exact hg0 (((activeConstraintMatrix_rank_eq_iff_ker_const G E_star V_star).mp hrank) ψ hMψ)

end ExtremePointsAndRank

end Papers.arxiv_2308_07396

end
