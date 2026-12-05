module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Definitions, Fact 1, and Lemma 1 for $MPC^{4+}_v$

This module defines the foundational graph-theoretic objects for the maximum vertex-covering
$4^+$-path packing problem ($MPC^{4+}_v$) on finite simple undirected graphs `SimpleGraph V`,
proves **Fact 1** (every feasible solution can be refined to paths of order between `4` and `7`
covering the same vertices) and **Lemma 1** (`|V(M)| ≥ (4 / 5) * opt(G)` for any maximum matching
`M`), and establishes the algebraic properties of the approximation ratio
`r = (15 + √505) / 20 < 1.874`.

## Main definitions

- `IsPathSubgraph`, `IsKPathSubgraph`, `IsGeKPath`: path subgraphs of a simple graph.
- `IsVertexPath`: vertex-list representation of a simple path, with bridge lemmas to
  `SimpleGraph.Walk.IsPath` and `Walk.toSubgraph`.
- `IsFeasiblePacking`, `IsBoundedFeasiblePacking`, `packingVertices`, `packingOrder`, `opt`:
  feasible solutions and optimal covered-vertex count for $MPC^{4+}_v$ (Notation 2).
- `IsPathCycleCover`, `IsFGFactor`: path-cycle covers and `[f, g]`-factors.
- `approxRatio`: the approximation ratio `(15 + √505) / 20`.

## Main results

- `fact01_bounded_refinement` and `fact01_exists_opt_bounded`: **Fact 1** (`main.tex:248`).
- `lemma01_nat` and `lemma01`: **Lemma 1** (`main.tex:267`).
- `approxRatio_sq_eq`, `approxRatio_lt`, `charging_identity`: algebraic identities for `r`.

## References

- M. Gong, Z.-Z. Chen, G. Lin, Z. Zhan, *An Approximation Algorithm for Covering Vertices by
  $4^+$-Paths*, arXiv:2304.12779 (2023).
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section PathDefs

variable {V : Type*}

/-- A subgraph `P` of `G` is a **path subgraph** if it equals `p.toSubgraph` for some simple path
`p : G.Walk u v`. -/
def IsPathSubgraph (G : SimpleGraph V) (P : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ P = p.toSubgraph

/-- A subgraph `P` of `G` is a **`k`-path** if it is the subgraph of a simple path on `k` vertices
(`p.length + 1 = k`). -/
def IsKPathSubgraph (G : SimpleGraph V) (k : ℕ) (P : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length + 1 = k ∧ P = p.toSubgraph

/-- A subgraph `P` of `G` is a **`k⁺`-path** if it is the subgraph of a simple path with at least
`k` vertices (`k ≤ p.length + 1`). -/
def IsGeKPath (G : SimpleGraph V) (k : ℕ) (P : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ k ≤ p.length + 1 ∧ P = p.toSubgraph

/-- A nonempty duplicate-free list of vertices whose consecutive entries are adjacent in `G`. -/
def IsVertexPath (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ l ≠ []

/-- Characterization of `IsPathSubgraph`. -/
theorem isPathSubgraph_iff {G : SimpleGraph V} {P : G.Subgraph} :
    IsPathSubgraph G P ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ P = p.toSubgraph := by rfl

/-- Characterization of `IsKPathSubgraph`. -/
theorem isKPathSubgraph_iff {G : SimpleGraph V} {k : ℕ} {P : G.Subgraph} :
    IsKPathSubgraph G k P ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length + 1 = k ∧ P = p.toSubgraph := by rfl

/-- Characterization of `IsGeKPath`. -/
theorem isGeKPath_iff {G : SimpleGraph V} {k : ℕ} {P : G.Subgraph} :
    IsGeKPath G k P ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ k ≤ p.length + 1 ∧ P = p.toSubgraph := by rfl

/-- Characterization of `IsVertexPath`. -/
theorem isVertexPath_iff {G : SimpleGraph V} {l : List V} :
    IsVertexPath G l ↔ l.Nodup ∧ l.IsChain G.Adj ∧ l ≠ [] := by rfl

/-- Every simple path `p` has `p.toSubgraph.verts.ncard = p.length + 1`. -/
theorem ncard_verts_toSubgraph_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.toSubgraph.verts.ncard = p.length + 1 := by
  classical
  have hverts : p.toSubgraph.verts = (p.support.toFinset : Set V) := by
    ext x
    simp
  rw [hverts, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support]

/-- Every simple path `p` has finite vertex set. -/
theorem finite_verts_toSubgraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.toSubgraph.verts.Finite := by
  rw [Walk.verts_toSubgraph]
  exact p.support.finite_toSet

/-- The support of a simple path satisfies `IsVertexPath`. -/
theorem IsVertexPath.of_walk_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : IsVertexPath G p.support :=
  ⟨hp.support_nodup, Walk.isChain_adj_support p, Walk.support_ne_nil p⟩

/-- Constructing a simple path walk from a vertex-list path `l`. -/
theorem IsVertexPath.exists_walk {G : SimpleGraph V} :
    ∀ {l : List V}, IsVertexPath G l →
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support = l ∧
        l.head? = some u ∧ l.getLast? = some v ∧ p.length + 1 = l.length
  | [], h => absurd rfl h.2.2
  | [a], _ =>
    ⟨a, a, Walk.nil, Walk.IsPath.nil, rfl, rfl, rfl, rfl⟩
  | a :: b :: t, ⟨hnodup, hchain, _⟩ => by
    have hab : G.Adj a b := List.IsChain.rel hchain
    have htail_chain : (b :: t).IsChain G.Adj := List.IsChain.tail hchain
    have hnodup' : (b :: t).Nodup := (List.nodup_cons.mp hnodup).2
    have ha_not : a ∉ b :: t := (List.nodup_cons.mp hnodup).1
    obtain ⟨u, v, p, hp, hsupp, hhead, hlast, hlen⟩ :=
      IsVertexPath.exists_walk ⟨hnodup', htail_chain, List.cons_ne_nil b t⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨a, v, Walk.cons hab p, ?_, ?_, rfl, ?_, ?_⟩
    · exact Walk.IsPath.cons hp (by rwa [hsupp])
    · simp [hsupp]
    · simpa [List.getLast?_cons_cons] using hlast
    · simp [hlen]

/-- Every `IsVertexPath G l` yields a path subgraph `P` with vertices `{x | x ∈ l}` and
cardinality `l.length`. -/
theorem IsVertexPath.exists_subgraph {G : SimpleGraph V} {l : List V} (hl : IsVertexPath G l) :
    ∃ P : G.Subgraph, IsPathSubgraph G P ∧ P.verts = {x | x ∈ l} ∧ P.verts.ncard = l.length := by
  obtain ⟨u, v, p, hp, hsupp, _, _, hlen⟩ := hl.exists_walk
  refine ⟨p.toSubgraph, ⟨u, v, p, hp, rfl⟩, ?_, ?_⟩
  · ext x; simp [hsupp]
  · rw [ncard_verts_toSubgraph_of_isPath hp, hlen]

/-- Every `IsVertexPath G l` with `k ≤ l.length` yields a `k⁺`-path subgraph with vertex set
`{x | x ∈ l}`. -/
theorem IsVertexPath.exists_geKPath {G : SimpleGraph V} {k : ℕ} {l : List V}
    (hl : IsVertexPath G l) (hk : k ≤ l.length) :
    ∃ P : G.Subgraph, IsGeKPath G k P ∧ P.verts = {x | x ∈ l} ∧ P.verts.ncard = l.length := by
  obtain ⟨u, v, p, hp, hsupp, _, _, hlen⟩ := hl.exists_walk
  refine ⟨p.toSubgraph, ⟨u, v, p, hp, hlen ▸ hk, rfl⟩, ?_, ?_⟩
  · ext x; simp [hsupp]
  · rw [ncard_verts_toSubgraph_of_isPath hp, hlen]

/-- Reversing a vertex-list path preserves `IsVertexPath`. -/
theorem IsVertexPath.reverse {G : SimpleGraph V} {l : List V} (hl : IsVertexPath G l) :
    IsVertexPath G l.reverse := by
  refine ⟨List.nodup_reverse.mpr hl.1, ?_, List.reverse_ne_nil_iff.mpr hl.2.2⟩
  exact List.isChain_reverse.mpr (hl.2.1.imp fun _ _ h => h.symm)

/-- Taking a nonempty prefix of a vertex-list path preserves `IsVertexPath`. -/
theorem IsVertexPath.take {G : SimpleGraph V} {l : List V} (hl : IsVertexPath G l) {n : ℕ}
    (hn : 0 < n) : IsVertexPath G (l.take n) := by
  refine ⟨hl.1.take, hl.2.1.take n, ?_⟩
  intro h
  have hlen : (l.take n).length = 0 := by simp [h]
  rw [List.length_take] at hlen
  have hlpos : 0 < l.length := List.length_pos_of_ne_nil hl.2.2
  omega

/-- Dropping a proper prefix of a vertex-list path preserves `IsVertexPath`. -/
theorem IsVertexPath.drop {G : SimpleGraph V} {l : List V} (hl : IsVertexPath G l) {n : ℕ}
    (hn : n < l.length) : IsVertexPath G (l.drop n) := by
  refine ⟨hl.1.drop, hl.2.1.drop n, ?_⟩
  intro h
  have hlen : (l.drop n).length = 0 := by simp [h]
  rw [List.length_drop] at hlen
  omega

/-- Appending two disjoint vertex-list paths connected by an edge between their endpoints yields
a vertex-list path. -/
theorem IsVertexPath.append {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : IsVertexPath G l₁) (h₂ : IsVertexPath G l₂)
    (hdisj : ∀ x ∈ l₁, x ∉ l₂)
    (hadj : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, G.Adj x y) :
    IsVertexPath G (l₁ ++ l₂) := by
  refine ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, fun x hx₁ y hy₂ hxy => hdisj x hx₁ (hxy ▸ hy₂)⟩,
    h₁.2.1.append h₂.2.1 hadj, List.append_ne_nil_of_left_ne_nil h₁.2.2 l₂⟩

/-- Monotonicity of `IsGeKPath` along subgraph inclusion `G₁ ≤ G₂`. -/
theorem IsGeKPath.map_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {k : ℕ} {P : G₁.Subgraph}
    (hP : IsGeKPath G₁ k P) :
    ∃ Q : G₂.Subgraph, IsGeKPath G₂ k Q ∧ Q.verts = P.verts := by
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := hP
  have hvp : IsVertexPath G₂ p.support :=
    ⟨hp.support_nodup, (Walk.isChain_adj_support p).imp fun _ _ h => hle h, Walk.support_ne_nil p⟩
  have hk : k ≤ p.support.length := by rw [Walk.length_support]; exact hlen
  obtain ⟨Q, hQ, hQv, _⟩ := hvp.exists_geKPath hk
  refine ⟨Q, hQ, ?_⟩
  ext x
  simp [hQv]

/-- Lifting a `k⁺`-path from an induced subgraph `G.induce S` to `G`. -/
theorem IsGeKPath.map_induce {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {P : (G.induce S).Subgraph} (hP : IsGeKPath (G.induce S) k P) :
    ∃ Q : G.Subgraph, IsGeKPath G k Q ∧ Q.verts = Subtype.val '' P.verts := by
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := hP
  let l : List V := p.support.map Subtype.val
  have hvp : IsVertexPath G l := by
    refine ⟨hp.support_nodup.map Subtype.val_injective, ?_,
      fun h => Walk.support_ne_nil p (List.map_eq_nil_iff.mp h)⟩
    exact List.isChain_map_of_isChain (f := Subtype.val) (fun _ _ h => h)
      (Walk.isChain_adj_support p)
  have hk : k ≤ l.length := by simpa [l, Walk.length_support] using hlen
  obtain ⟨Q, hQ, hQv, _⟩ := hvp.exists_geKPath hk
  refine ⟨Q, hQ, ?_⟩
  ext x
  simp [hQv, l]

/-- Restricting a `k⁺`-path of `G` whose vertices all lie in `S` to `G.induce S`. -/
theorem IsGeKPath.restrict_induce {G : SimpleGraph V} {S : Set V} {k : ℕ} {P : G.Subgraph}
    (hP : IsGeKPath G k P) (hsub : P.verts ⊆ S) :
    ∃ Q : (G.induce S).Subgraph, IsGeKPath (G.induce S) k Q ∧
      Subtype.val '' Q.verts = P.verts := by
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := hP
  have hsupp : ∀ x ∈ p.support, x ∈ S := fun x hx => hsub (by simpa using hx)
  let l : List S := p.support.attach.map fun x => ⟨x.1, hsupp x.1 x.2⟩
  have hval : l.map Subtype.val = p.support := by
    simp [l, List.map_map]
  have hnd : l.Nodup := List.Nodup.of_map Subtype.val (hval ▸ hp.support_nodup)
  have hch : l.IsChain (G.induce S).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hchp := List.isChain_iff_getElem.mp (Walk.isChain_adj_support p) i (by
      have hl : l.length = p.support.length := by simp [l]
      omega)
    simpa [l] using hchp
  have hne : l ≠ [] := by
    intro h
    have : p.support = [] := by rw [← hval, h]; rfl
    exact Walk.support_ne_nil p this
  have hk : k ≤ l.length := by simpa [l, Walk.length_support] using hlen
  have hvp : IsVertexPath (G.induce S) l := ⟨hnd, hch, hne⟩
  obtain ⟨Q, hQ, hQv, _⟩ := hvp.exists_geKPath hk
  refine ⟨Q, hQ, ?_⟩
  ext x
  simp only [Set.mem_image, hQv, Set.mem_ofPred_eq, Walk.mem_verts_toSubgraph]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hval]
    exact List.mem_map_of_mem hy
  · intro hx
    exact ⟨⟨x, hsupp x hx⟩, List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩, rfl⟩

/-- Every `k⁺`-path has vertex cardinality at least `k`. -/
theorem IsGeKPath.le_ncard_verts {G : SimpleGraph V} {k : ℕ} {P : G.Subgraph}
    (hP : IsGeKPath G k P) : k ≤ P.verts.ncard := by
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := hP
  rwa [ncard_verts_toSubgraph_of_isPath hp]

/-- Every `k⁺`-path is a path subgraph. -/
theorem IsGeKPath.isPathSubgraph {G : SimpleGraph V} {k : ℕ} {P : G.Subgraph}
    (hP : IsGeKPath G k P) : IsPathSubgraph G P := by
  obtain ⟨u, v, p, hp, _, rfl⟩ := hP
  exact ⟨u, v, p, hp, rfl⟩

/-- Every path subgraph has finite vertex set. -/
theorem IsPathSubgraph.verts_finite {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsPathSubgraph G P) : P.verts.Finite := by
  obtain ⟨_, _, p, _, rfl⟩ := hP
  exact finite_verts_toSubgraph p

end PathDefs

section FeasiblePackings

variable {V : Type*}

/-- A collection `ℱ` of subgraphs of `G` is a **feasible solution** for $MPC^{4+}_v$ if every
member is a $4^+$-path in `G` and distinct members are pairwise vertex-disjoint. -/
def IsFeasiblePacking (G : SimpleGraph V) (ℱ : Set G.Subgraph) : Prop :=
  (∀ P ∈ ℱ, IsGeKPath G 4 P) ∧ ℱ.Pairwise fun P Q => Disjoint P.verts Q.verts

/-- A feasible solution whose paths all have order at most `7` (hence between `4` and `7`,
cf. Fact 1). -/
def IsBoundedFeasiblePacking (G : SimpleGraph V) (ℱ : Set G.Subgraph) : Prop :=
  IsFeasiblePacking G ℱ ∧ ∀ P ∈ ℱ, P.verts.ncard ≤ 7

/-- The set of vertices covered by a collection `ℱ` of subgraphs. -/
def packingVertices {G : SimpleGraph V} (ℱ : Set G.Subgraph) : Set V :=
  ⋃ P ∈ ℱ, P.verts

/-- The total number of vertices covered by a collection `ℱ` of subgraphs. -/
noncomputable def packingOrder {G : SimpleGraph V} (ℱ : Set G.Subgraph) : ℕ :=
  (packingVertices ℱ).ncard

/-- `opt(G)` (Notation 2): the maximum number of vertices covered by a feasible $MPC^{4+}_v$
solution in `G`. -/
noncomputable def opt (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧ packingOrder ℱ = k}

/-- Characterization of `IsFeasiblePacking`. -/
theorem isFeasiblePacking_iff {G : SimpleGraph V} {ℱ : Set G.Subgraph} :
    IsFeasiblePacking G ℱ ↔
      (∀ P ∈ ℱ, IsGeKPath G 4 P) ∧ ℱ.Pairwise fun P Q => Disjoint P.verts Q.verts := by rfl

/-- Characterization of `IsBoundedFeasiblePacking`. -/
theorem isBoundedFeasiblePacking_iff {G : SimpleGraph V} {ℱ : Set G.Subgraph} :
    IsBoundedFeasiblePacking G ℱ ↔
      IsFeasiblePacking G ℱ ∧ ∀ P ∈ ℱ, P.verts.ncard ≤ 7 := by rfl

/-- Membership characterization for `packingVertices`. -/
theorem mem_packingVertices_iff {G : SimpleGraph V} {ℱ : Set G.Subgraph} {x : V} :
    x ∈ packingVertices ℱ ↔ ∃ P ∈ ℱ, x ∈ P.verts := by
  simp [packingVertices]

/-- Characterization of `packingOrder`. -/
theorem packingOrder_eq_ncard {G : SimpleGraph V} (ℱ : Set G.Subgraph) :
    packingOrder ℱ = (packingVertices ℱ).ncard := by rfl

/-- The empty collection is a feasible packing. -/
theorem isFeasiblePacking_empty (G : SimpleGraph V) : IsFeasiblePacking G ∅ :=
  ⟨fun _ h => absurd h (Set.notMem_empty _), Set.pairwise_empty _⟩

/-- The empty collection is a bounded feasible packing. -/
theorem isBoundedFeasiblePacking_empty (G : SimpleGraph V) : IsBoundedFeasiblePacking G ∅ :=
  ⟨isFeasiblePacking_empty G, fun _ h => absurd h (Set.notMem_empty _)⟩

/-- The empty collection covers zero vertices. -/
@[simp]
theorem packingOrder_empty (G : SimpleGraph V) : packingOrder (∅ : Set G.Subgraph) = 0 := by
  simp [packingOrder, packingVertices]

/-- A singleton $4^+$-path is a feasible packing. -/
theorem isFeasiblePacking_singleton {G : SimpleGraph V} {P : G.Subgraph} (hP : IsGeKPath G 4 P) :
    IsFeasiblePacking G {P} :=
  ⟨fun Q hQ => by rwa [Set.mem_singleton_iff.mp hQ], Set.pairwise_singleton _ _⟩

/-- The covered vertices of a singleton packing equal the path's vertex set. -/
@[simp]
theorem packingVertices_singleton {G : SimpleGraph V} (P : G.Subgraph) :
    packingVertices ({P} : Set G.Subgraph) = P.verts := by
  simp [packingVertices]

/-- The order of a singleton packing equals the path's vertex count. -/
@[simp]
theorem packingOrder_singleton {G : SimpleGraph V} (P : G.Subgraph) :
    packingOrder ({P} : Set G.Subgraph) = P.verts.ncard := by
  simp [packingOrder]

/-- The union of two vertex-disjoint feasible packings is a feasible packing. -/
theorem IsFeasiblePacking.union {G : SimpleGraph V} {ℱ₁ ℱ₂ : Set G.Subgraph}
    (h₁ : IsFeasiblePacking G ℱ₁) (h₂ : IsFeasiblePacking G ℱ₂)
    (hdisj : Disjoint (packingVertices ℱ₁) (packingVertices ℱ₂)) :
    IsFeasiblePacking G (ℱ₁ ∪ ℱ₂) := by
  refine ⟨?_, ?_⟩
  · intro P hP
    rcases hP with hP | hP
    · exact h₁.1 P hP
    · exact h₂.1 P hP
  · intro P hP Q hQ hne
    rcases hP with hP | hP <;> rcases hQ with hQ | hQ
    · exact h₁.2 hP hQ hne
    · exact hdisj.mono (Set.subset_biUnion_of_mem hP) (Set.subset_biUnion_of_mem hQ)
    · exact (hdisj.mono (Set.subset_biUnion_of_mem hQ) (Set.subset_biUnion_of_mem hP)).symm
    · exact h₂.2 hP hQ hne

/-- The order of the union of two vertex-disjoint finite packings is the sum of their orders. -/
theorem packingOrder_union_of_disjoint [Finite V] {G : SimpleGraph V} {ℱ₁ ℱ₂ : Set G.Subgraph}
    (hdisj : Disjoint (packingVertices ℱ₁) (packingVertices ℱ₂)) :
    packingOrder (ℱ₁ ∪ ℱ₂) = packingOrder ℱ₁ + packingOrder ℱ₂ := by
  have hunion : packingVertices (ℱ₁ ∪ ℱ₂) = packingVertices ℱ₁ ∪ packingVertices ℱ₂ := by
    ext x
    simp only [packingVertices, Set.mem_iUnion, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨P, hP | hP, hx⟩
      · exact Or.inl ⟨P, hP, hx⟩
      · exact Or.inr ⟨P, hP, hx⟩
    · rintro (⟨P, hP, hx⟩ | ⟨P, hP, hx⟩)
      · exact ⟨P, Or.inl hP, hx⟩
      · exact ⟨P, Or.inr hP, hx⟩
  rw [packingOrder, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rfl

/-- Every feasible packing on a finite graph covers at most `Nat.card V` vertices. -/
theorem packingOrder_le_natCard [Finite V] {G : SimpleGraph V} (ℱ : Set G.Subgraph) :
    packingOrder ℱ ≤ Nat.card V := by
  classical
  have h := Set.ncard_le_ncard (Set.subset_univ (packingVertices ℱ)) Set.finite_univ
  simpa [packingOrder, Set.ncard_univ] using h

/-- The set of achievable feasible packing orders is bounded above on finite graphs. -/
theorem bddAbove_packingOrders [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧ packingOrder ℱ = k} :=
  ⟨Nat.card V, fun _ ⟨ℱ, _, hℱ⟩ => hℱ ▸ packingOrder_le_natCard ℱ⟩

/-- Every feasible packing has order at most `opt G`. -/
theorem IsFeasiblePacking.packingOrder_le_opt [Finite V] {G : SimpleGraph V} {ℱ : Set G.Subgraph}
    (hℱ : IsFeasiblePacking G ℱ) : packingOrder ℱ ≤ opt G :=
  le_csSup (bddAbove_packingOrders G) ⟨ℱ, hℱ, rfl⟩

/-- On a finite graph, `opt G` is attained by some feasible packing. -/
theorem exists_opt_packing [Finite V] (G : SimpleGraph V) :
    ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧ packingOrder ℱ = opt G := by
  have hne : {k : ℕ | ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧ packingOrder ℱ = k}.Nonempty :=
    ⟨0, ∅, isFeasiblePacking_empty G, packingOrder_empty G⟩
  exact Nat.sSup_mem hne (bddAbove_packingOrders G)

/-- `opt G ≤ Nat.card V` on any finite graph. -/
theorem opt_le_natCard [Finite V] (G : SimpleGraph V) : opt G ≤ Nat.card V := by
  obtain ⟨ℱ, _, hℱ⟩ := exists_opt_packing G
  exact hℱ ▸ packingOrder_le_natCard ℱ

/-- If a single $4^+$-path `P` exists in `G`, then `P.verts.ncard ≤ opt G`. -/
theorem IsGeKPath.ncard_verts_le_opt [Finite V] {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsGeKPath G 4 P) : P.verts.ncard ≤ opt G := by
  have := (isFeasiblePacking_singleton hP).packingOrder_le_opt
  simpa using this

/-- If `G` contains no $4^+$-path, then `opt G = 0`. -/
theorem opt_eq_zero_of_no_geFourPath [Finite V] {G : SimpleGraph V}
    (hno : ∀ P : G.Subgraph, ¬IsGeKPath G 4 P) : opt G = 0 := by
  obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing G
  have hempty : ℱ = ∅ := by
    ext P
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hP
    exact hno P (hℱ.1 P hP)
  rw [← hord, hempty, packingOrder_empty]

/-- Monotonicity of `opt` under subgraph inclusion `G₁ ≤ G₂`. -/
theorem opt_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) : opt G₁ ≤ opt G₂ := by
  classical
  obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing G₁
  have hex : ∀ P : ℱ, ∃ Q : G₂.Subgraph, IsGeKPath G₂ 4 Q ∧ Q.verts = P.1.verts := fun P =>
    (hℱ.1 P.1 P.2).map_le hle
  choose f hf_path hf_verts using hex
  let 𝒢 : Set G₂.Subgraph := Set.range f
  have h𝒢 : IsFeasiblePacking G₂ 𝒢 := by
    refine ⟨?_, ?_⟩
    · rintro Q ⟨P, rfl⟩
      exact hf_path P
    · rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
      have hpne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg f (Subtype.ext h))
      rw [hf_verts P₁, hf_verts P₂]
      exact hℱ.2 P₁.2 P₂.2 hpne
  have hv : packingVertices 𝒢 = packingVertices ℱ := by
    ext x
    simp only [packingVertices, 𝒢, Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · rintro ⟨Q, ⟨P, rfl⟩, hx⟩
      exact ⟨P.1, P.2, hf_verts P ▸ hx⟩
    · rintro ⟨P, hP, hx⟩
      exact ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, (hf_verts ⟨P, hP⟩).symm ▸ hx⟩
  rw [← hord, packingOrder, ← hv]
  exact h𝒢.packingOrder_le_opt

/-- Any feasible packing in an induced subgraph `G.induce S` lifts to a feasible packing in `G`
covering the image of its vertices in `S`. -/
theorem IsFeasiblePacking.map_induce {G : SimpleGraph V} {S : Set V}
    {ℱ : Set (G.induce S).Subgraph} (hℱ : IsFeasiblePacking (G.induce S) ℱ) :
    ∃ 𝒢 : Set G.Subgraph, IsFeasiblePacking G 𝒢 ∧
      packingVertices 𝒢 = Subtype.val '' packingVertices ℱ ∧
      packingOrder 𝒢 = packingOrder ℱ := by
  classical
  have hex : ∀ P : ℱ, ∃ Q : G.Subgraph, IsGeKPath G 4 Q ∧ Q.verts = Subtype.val '' P.1.verts :=
    fun P => (hℱ.1 P.1 P.2).map_induce
  choose f hf_path hf_verts using hex
  let 𝒢 : Set G.Subgraph := Set.range f
  have h𝒢 : IsFeasiblePacking G 𝒢 := by
    refine ⟨?_, ?_⟩
    · rintro Q ⟨P, rfl⟩; exact hf_path P
    · rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
      have hpne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg f (Subtype.ext h))
      rw [hf_verts P₁, hf_verts P₂]
      exact Set.disjoint_image_of_injective Subtype.val_injective (hℱ.2 P₁.2 P₂.2 hpne)
  have hv : packingVertices 𝒢 = Subtype.val '' packingVertices ℱ := by
    ext x
    simp only [packingVertices, 𝒢, Set.mem_iUnion, Set.mem_range, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, hx⟩
      rw [hf_verts P] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, ⟨P.1, P.2, hy⟩, rfl⟩
    · rintro ⟨y, ⟨P, hP, hy⟩, rfl⟩
      exact ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, by rw [hf_verts ⟨P, hP⟩]; exact ⟨y, hy, rfl⟩⟩
  refine ⟨𝒢, h𝒢, hv, ?_⟩
  rw [packingOrder, hv, Set.ncard_image_of_injective _ Subtype.val_injective]
  rfl

/-- `opt (G.induce S) ≤ opt G` for every vertex subset `S`. -/
theorem opt_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) : opt (G.induce S) ≤ opt G := by
  obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing (G.induce S)
  obtain ⟨𝒢, h𝒢, _, hord'⟩ := hℱ.map_induce
  rw [← hord, ← hord']
  exact h𝒢.packingOrder_le_opt

/-- Every feasible packing on a finite graph is a finite collection of subgraphs (since distinct
members are nonempty and pairwise vertex-disjoint). -/
theorem IsFeasiblePacking.finite [Finite V] {G : SimpleGraph V} {ℱ : Set G.Subgraph}
    (hℱ : IsFeasiblePacking G ℱ) : ℱ.Finite := by
  classical
  have hex : ∀ P : ℱ, ∃ v : V, v ∈ P.1.verts := fun P => by
    have h4 := (hℱ.1 P.1 P.2).le_ncard_verts
    have hne : P.1.verts.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    exact hne
  choose rep hrep using hex
  have hinj : Function.Injective rep := by
    intro P₁ P₂ heq
    by_contra hne
    have hdisj := hℱ.2 P₁.2 P₂.2 (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj (hrep P₁) (heq ▸ hrep P₂)
  have : Finite ℱ := Finite.of_injective rep hinj
  exact Set.toFinite ℱ

/-- General finite disjoint union cardinality formula for vertex sets. -/
theorem ncard_biUnion_finset_of_pairwiseDisjoint [Finite V] {α : Type*}
    (s : Finset α) (f : α → Set V)
    (hdisj : (s : Set α).Pairwise fun a b => Disjoint (f a) (f b)) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hdisj_at : Disjoint (f a) (⋃ b ∈ t, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hbt
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hbt)
        (fun h => hat (h ▸ hbt))
    have hdisj_t : (t : Set α).Pairwise fun x y => Disjoint (f x) (f y) :=
      hdisj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_at (Set.toFinite _) (Set.toFinite _),
      Finset.sum_insert hat, ih hdisj_t]

/-- The order of a finite feasible packing equals the sum of the vertex counts of its paths. -/
theorem IsFeasiblePacking.packingOrder_eq_sum [Finite V] {G : SimpleGraph V} {ℱ : Set G.Subgraph}
    (hℱ : IsFeasiblePacking G ℱ) :
    packingOrder ℱ = ∑ P ∈ hℱ.finite.toFinset, P.verts.ncard := by
  classical
  have hcov : packingVertices ℱ = ⋃ P ∈ hℱ.finite.toFinset, P.verts := by
    ext x; simp [packingVertices]
  rw [packingOrder, hcov]
  apply ncard_biUnion_finset_of_pairwiseDisjoint
  intro P hP Q hQ hne
  exact hℱ.2 (hℱ.finite.mem_toFinset.mp hP) (hℱ.finite.mem_toFinset.mp hQ) hne

end FeasiblePackings

section Fact01

variable {V : Type*}

/-- Any vertex-list path of length at least `4` can be partitioned into a list of vertex-disjoint
paths each of length between `4` and `7`, covering the exact same set of vertices. -/
theorem split_vertexPath_four_to_seven {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ l : List V, l.length = n → IsVertexPath G l → 4 ≤ l.length →
      ∃ ls : List (List V),
        (∀ q ∈ ls, IsVertexPath G q ∧ 4 ≤ q.length ∧ q.length ≤ 7) ∧
        ls.Pairwise (fun q₁ q₂ => ∀ x ∈ q₁, x ∉ q₂) ∧
        ∀ x, (∃ q ∈ ls, x ∈ q) ↔ x ∈ l := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hl h4
    by_cases hle7 : l.length ≤ 7
    · refine ⟨[l], ?_, List.pairwise_singleton _ _, ?_⟩
      · intro q hq
        rw [List.mem_singleton.mp hq]
        exact ⟨hl, h4, hle7⟩
      · intro x; simp
    · have hge8 : 8 ≤ l.length := by omega
      let l₁ := l.take 4
      let l₂ := l.drop 4
      have h₁ : IsVertexPath G l₁ := hl.take (by omega)
      have h₂ : IsVertexPath G l₂ := hl.drop (by omega)
      have hlen₁ : l₁.length = 4 := by simp [l₁]; omega
      have hlen₂ : l₂.length = l.length - 4 := List.length_drop
      have hlt : l₂.length < n := by omega
      have h4₂ : 4 ≤ l₂.length := by omega
      obtain ⟨ls₂, hls₂_ok, hls₂_pw, hls₂_cov⟩ := ih l₂.length hlt l₂ rfl h₂ h4₂
      have hdisj₁₂ : ∀ x ∈ l₁, x ∉ l₂ := by
        intro x hx₁ hx₂
        have hnd : (l₁ ++ l₂).Nodup := by simpa [l₁, l₂, List.take_append_drop] using hl.1
        exact (List.nodup_append.mp hnd).2.2 x hx₁ x hx₂ rfl
      refine ⟨l₁ :: ls₂, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq₂
        · exact ⟨h₁, by omega, by omega⟩
        · exact hls₂_ok q hq₂
      · rw [List.pairwise_cons]
        refine ⟨fun q hq x hx₁ hxq => hdisj₁₂ x hx₁ ((hls₂_cov x).mp ⟨q, hq, hxq⟩), hls₂_pw⟩
      · intro x
        constructor
        · rintro ⟨q, hq, hxq⟩
          rcases List.mem_cons.mp hq with rfl | hq₂
          · exact List.mem_of_mem_take hxq
          · exact List.mem_of_mem_drop ((hls₂_cov x).mp ⟨q, hq₂, hxq⟩)
        · intro hx
          have hx' : x ∈ l₁ ++ l₂ := by simpa [l₁, l₂, List.take_append_drop] using hx
          rcases List.mem_append.mp hx' with hx₁ | hx₂
          · exact ⟨l₁, List.mem_cons_self, hx₁⟩
          · obtain ⟨q, hq, hxq⟩ := (hls₂_cov x).mpr hx₂
            exact ⟨q, List.mem_cons_of_mem l₁ hq, hxq⟩

/-- A single $4^+$-path subgraph refines into a bounded feasible packing (`4 ≤ |P| ≤ 7`) covering
the exact same vertex set. -/
theorem refine_single_geFourPath {G : SimpleGraph V} {P : G.Subgraph} (hP : IsGeKPath G 4 P) :
    ∃ ℱ : Set G.Subgraph, IsBoundedFeasiblePacking G ℱ ∧ packingVertices ℱ = P.verts := by
  classical
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := hP
  have hvp : IsVertexPath G p.support := IsVertexPath.of_walk_isPath hp
  have h4 : 4 ≤ p.support.length := by rw [Walk.length_support]; exact hlen
  obtain ⟨ls, hls_ok, hls_pw, hls_cov⟩ := split_vertexPath_four_to_seven _ p.support rfl hvp h4
  have hex : ∀ q : {q // q ∈ ls}, ∃ Q : G.Subgraph,
      IsGeKPath G 4 Q ∧ Q.verts = {x | x ∈ q.1} ∧ Q.verts.ncard = q.1.length := fun q =>
    (hls_ok q.1 q.2).1.exists_geKPath (hls_ok q.1 q.2).2.1
  choose f hf_path hf_verts hf_card using hex
  let ℱ : Set G.Subgraph := Set.range f
  have hdisj_list : ∀ i j (hi : i < ls.length) (hj : j < ls.length), i ≠ j →
      ∀ x ∈ ls[i], x ∉ ls[j] := by
    intro i j hi hj hne x hxi hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hls_pw i j hi hj hlt x hxi hxj
    · exact List.pairwise_iff_getElem.mp hls_pw j i hj hi hgt x hxj hxi
  refine ⟨ℱ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨q, rfl⟩; exact hf_path q
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
    have hqne : q₁.1 ≠ q₂.1 := fun h => hne (congrArg f (Subtype.ext h))
    rw [hf_verts q₁, hf_verts q₂, Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem q₁.2
    obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem q₂.2
    have hij : i ≠ j := by
      rintro rfl
      exact hqne (hqi.symm.trans hqj)
    exact hdisj_list i j hi hj hij x (hqi ▸ hx₁) (hqj ▸ hx₂)
  · rintro _ ⟨q, rfl⟩
    rw [hf_card q]
    exact (hls_ok q.1 q.2).2.2
  · ext x
    simp only [packingVertices, ℱ, Set.mem_iUnion, Set.mem_range, exists_prop,
      Walk.mem_verts_toSubgraph]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hx⟩
      rw [hf_verts q] at hx
      exact (hls_cov x).mp ⟨q.1, q.2, hx⟩
    · intro hx
      obtain ⟨q, hq, hxq⟩ := (hls_cov x).mpr hx
      exact ⟨f ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, by rw [hf_verts ⟨q, hq⟩]; exact hxq⟩

/-- **Fact 1 (`fact01`, `main.tex:248`)**: Every feasible $MPC^{4+}_v$ solution `ℱ` can be refined
into a feasible solution `ℱ'` whose paths all have order between `4` and `7` and that covers the
exact same vertex set (hence has the same order). -/
theorem fact01_bounded_refinement {G : SimpleGraph V} {ℱ : Set G.Subgraph}
    (hℱ : IsFeasiblePacking G ℱ) :
    ∃ ℱ' : Set G.Subgraph, IsBoundedFeasiblePacking G ℱ' ∧
      packingVertices ℱ' = packingVertices ℱ ∧ packingOrder ℱ' = packingOrder ℱ := by
  classical
  have href : ∀ P : ℱ, ∃ 𝒢 : Set G.Subgraph,
      IsBoundedFeasiblePacking G 𝒢 ∧ packingVertices 𝒢 = P.1.verts := fun P =>
    refine_single_geFourPath (hℱ.1 P.1 P.2)
  choose g hg_bnd hg_verts using href
  let ℱ' : Set G.Subgraph := ⋃ P : ℱ, g P
  have hverts : packingVertices ℱ' = packingVertices ℱ := by
    ext x
    simp only [packingVertices, ℱ', Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Q, ⟨P, hQP⟩, hxQ⟩
      have hxP : x ∈ P.1.verts := by
        rw [← hg_verts P]
        exact Set.mem_biUnion hQP hxQ
      exact ⟨P.1, P.2, hxP⟩
    · rintro ⟨P, hP, hxP⟩
      have hx' : x ∈ packingVertices (g ⟨P, hP⟩) := by rwa [hg_verts ⟨P, hP⟩]
      obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx'
      exact ⟨Q, ⟨⟨P, hP⟩, hQ⟩, hxQ⟩
  refine ⟨ℱ', ⟨⟨?_, ?_⟩, ?_⟩, hverts, by simp [packingOrder, hverts]⟩
  · intro Q hQ
    obtain ⟨P, hQP⟩ := Set.mem_iUnion.mp hQ
    exact (hg_bnd P).1.1 Q hQP
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨P₁, h₁⟩ := Set.mem_iUnion.mp hQ₁
    obtain ⟨P₂, h₂⟩ := Set.mem_iUnion.mp hQ₂
    by_cases hP : P₁ = P₂
    · subst hP
      exact (hg_bnd P₁).1.2 h₁ h₂ hne
    · have hpne : P₁.1 ≠ P₂.1 := fun h => hP (Subtype.ext h)
      have hdisjP := hℱ.2 P₁.2 P₂.2 hpne
      have hsub₁ : Q₁.verts ⊆ P₁.1.verts := by
        rw [← hg_verts P₁]; exact Set.subset_biUnion_of_mem h₁
      have hsub₂ : Q₂.verts ⊆ P₂.1.verts := by
        rw [← hg_verts P₂]; exact Set.subset_biUnion_of_mem h₂
      exact hdisjP.mono hsub₁ hsub₂
  · intro Q hQ
    obtain ⟨P, hQP⟩ := Set.mem_iUnion.mp hQ
    exact (hg_bnd P).2 Q hQP

/-- **Fact 1 (optimal attainment)**: Every finite graph admits an optimal $MPC^{4+}_v$ solution
whose paths all have order between `4` and `7`. -/
theorem fact01_exists_opt_bounded [Finite V] (G : SimpleGraph V) :
    ∃ ℱ : Set G.Subgraph, IsBoundedFeasiblePacking G ℱ ∧ packingOrder ℱ = opt G := by
  obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing G
  obtain ⟨ℱ', hℱ', _, hord'⟩ := fact01_bounded_refinement hℱ
  exact ⟨ℱ', hℱ', hord'.trans hord⟩

end Fact01

section Lemma01

variable {V : Type*}

/-- The empty subgraph `⊥` is a matching. -/
private theorem isMatching_bot {G : SimpleGraph V} : (⊥ : G.Subgraph).IsMatching :=
  fun _ h => absurd h (Set.notMem_empty _)

/-- A single-edge subgraph `G.subgraphOfAdj hab` is a matching. -/
private theorem isMatching_subgraphOfAdj {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (G.subgraphOfAdj hab).IsMatching := by
  have hne : a ≠ b := hab.ne
  intro v hv
  simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · refine ⟨b, by simp [subgraphOfAdj_adj], fun w hw => ?_⟩
    simp only [subgraphOfAdj_adj, Sym2.eq_iff] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd rfl hne
  · refine ⟨a, by simp [subgraphOfAdj_adj], fun w hw => ?_⟩
    simp only [subgraphOfAdj_adj, Sym2.eq_iff] at hw
    rcases hw with ⟨hba, _⟩ | ⟨rfl, _⟩
    · exact absurd hba hne
    · rfl

/-- Taking alternating consecutive pairs from a vertex-list path yields a matching covering at
least `2 * (l.length / 2)` vertices inside `{x | x ∈ l}`. -/
private theorem oddPairs_matching {G : SimpleGraph V} :
    ∀ l : List V, IsVertexPath G l →
      ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ {x | x ∈ l} ∧
        2 * (l.length / 2) ≤ M.verts.ncard := by
  intro l
  induction l using List.twoStepInduction with
  | nil => intro h; exact absurd rfl h.2.2
  | singleton a =>
    intro _
    refine ⟨⊥, isMatching_bot, by simp, by simp⟩
  | cons_cons a b t ih =>
    intro ⟨hnodup, hchain, _⟩
    have hab : G.Adj a b := List.IsChain.rel hchain
    have ha_not : a ∉ b :: t := (List.nodup_cons.mp hnodup).1
    have hbt_nodup : (b :: t).Nodup := (List.nodup_cons.mp hnodup).2
    have hb_not : b ∉ t := (List.nodup_cons.mp hbt_nodup).1
    have hab_ne : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
    cases t with
    | nil =>
      let M := G.subgraphOfAdj hab
      refine ⟨M, isMatching_subgraphOfAdj hab, ?_, ?_⟩
      · intro x hx
        simp only [M, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp
      · have hcard : M.verts.ncard = 2 := by
          simp [M, subgraphOfAdj_verts, Set.ncard_pair hab_ne]
        simp [hcard]
    | cons c t' =>
      have ht_nodup : (c :: t').Nodup := (List.nodup_cons.mp hbt_nodup).2
      have ht_chain : (c :: t').IsChain G.Adj := List.IsChain.tail (List.IsChain.tail hchain)
      obtain ⟨M', hM', hsub', hcard'⟩ := ih ⟨ht_nodup, ht_chain, List.cons_ne_nil c t'⟩
      have ha_not_t : a ∉ c :: t' := fun h => ha_not (List.mem_cons_of_mem b h)
      have hdisj : Disjoint (G.subgraphOfAdj hab).verts M'.verts := by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hxt := hsub' hx₂
        simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁
        rcases hx₁ with rfl | rfl
        · exact ha_not_t hxt
        · exact hb_not hxt
      let M := G.subgraphOfAdj hab ⊔ M'
      have hM : M.IsMatching := by
        intro v hv
        simp only [M, Subgraph.verts_sup, Set.mem_union] at hv
        rcases hv with hv₁ | hv₂
        · obtain ⟨w, hw, huniq⟩ := isMatching_subgraphOfAdj hab hv₁
          refine ⟨w, Or.inl hw, fun z hz => ?_⟩
          rcases hz with hz₁ | hz₂
          · exact huniq z hz₁
          · exact absurd (M'.edge_vert hz₂) (Set.disjoint_left.mp hdisj hv₁)
        · obtain ⟨w, hw, huniq⟩ := hM' hv₂
          refine ⟨w, Or.inr hw, fun z hz => ?_⟩
          rcases hz with hz₁ | hz₂
          · exact absurd ((G.subgraphOfAdj hab).edge_vert hz₁)
              (Set.disjoint_right.mp hdisj hv₂)
          · exact huniq z hz₂
      have hsub : M.verts ⊆ {x | x ∈ a :: b :: c :: t'} := by
        intro x hx
        rcases hx with hx₁ | hx₂
        · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁
          rcases hx₁ with rfl | rfl <;> simp
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (hsub' hx₂))
      have hfin' : M'.verts.Finite := (List.finite_toSet (c :: t')).subset hsub'
      have hcard : M.verts.ncard = 2 + M'.verts.ncard := by
        change ((G.subgraphOfAdj hab).verts ∪ M'.verts).ncard = 2 + M'.verts.ncard
        rw [Set.ncard_union_eq hdisj (by simp [subgraphOfAdj_verts]) hfin',
          subgraphOfAdj_verts, Set.ncard_pair hab_ne]
      refine ⟨M, hM, hsub, ?_⟩
      simp only [List.length_cons] at hcard' ⊢
      omega

/-- Every $4^+$-path `P` contains a matching `M_P` with `M_P.verts ⊆ P.verts` and
`4 * P.verts.ncard ≤ 5 * M_P.verts.ncard`. -/
theorem exists_matching_of_geFourPath {G : SimpleGraph V} {P : G.Subgraph}
    (hP : IsGeKPath G 4 P) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ P.verts ∧
      4 * P.verts.ncard ≤ 5 * M.verts.ncard := by
  obtain ⟨u, v, p, hp, hlen, rfl⟩ := hP
  obtain ⟨M, hM, hsub, hcard⟩ := oddPairs_matching p.support (IsVertexPath.of_walk_isPath hp)
  have hsub' : M.verts ⊆ p.toSubgraph.verts := fun x hx => by
    have := hsub hx
    simpa using this
  have hPcard : p.toSubgraph.verts.ncard = p.support.length := by
    rw [ncard_verts_toSubgraph_of_isPath hp, Walk.length_support]
  have h4 : 4 ≤ p.support.length := by rw [Walk.length_support]; exact hlen
  refine ⟨M, hM, hsub', ?_⟩
  rw [hPcard]
  omega

/-- The supremum of a finite family of vertex-disjoint matchings is a matching. -/
theorem isMatching_sup_finset {G : SimpleGraph V} {α : Type*}
    (s : Finset α) (m : α → G.Subgraph)
    (hm : ∀ a ∈ s, (m a).IsMatching)
    (hdisj : (s : Set α).Pairwise fun a b => Disjoint (m a).verts (m b).verts) :
    (s.sup m).IsMatching ∧ (s.sup m).verts = ⋃ a ∈ s, (m a).verts := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨isMatching_bot, by simp⟩
  | @insert a t hat ih =>
    have hmt : ∀ b ∈ t, (m b).IsMatching := fun b hb => hm b (Finset.mem_insert_of_mem hb)
    have hdt : (t : Set α).Pairwise fun x y => Disjoint (m x).verts (m y).verts :=
      hdisj.mono (fun x hx => Finset.mem_insert_of_mem hx)
    obtain ⟨hsup_m, hsup_v⟩ := ih hmt hdt
    have hdisj_at : Disjoint (m a).verts (t.sup m).verts := by
      rw [hsup_v, Set.disjoint_iUnion₂_right]
      intro b hbt
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hbt)
        (fun h => hat (h ▸ hbt))
    rw [Finset.sup_insert]
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [Subgraph.verts_sup, Set.mem_union] at hv
      rcases hv with hv₁ | hv₂
      · obtain ⟨w, hw, huniq⟩ := hm a (Finset.mem_insert_self a t) hv₁
        refine ⟨w, Or.inl hw, fun z hz => ?_⟩
        rcases hz with hz₁ | hz₂
        · exact huniq z hz₁
        · exact absurd ((t.sup m).edge_vert hz₂) (Set.disjoint_left.mp hdisj_at hv₁)
      · obtain ⟨w, hw, huniq⟩ := hsup_m hv₂
        refine ⟨w, Or.inr hw, fun z hz => ?_⟩
        rcases hz with hz₁ | hz₂
        · exact absurd ((m a).edge_vert hz₁) (Set.disjoint_right.mp hdisj_at hv₂)
        · exact huniq z hz₂
    · rw [Subgraph.verts_sup, hsup_v, Finset.set_biUnion_insert]

/-- **Lemma 1 (`lemma01`, `main.tex:267`, integer form)**: For any maximum matching `M` of a finite
graph `G`, `4 * opt(G) ≤ 5 * |V(M)|`. -/
theorem lemma01_nat [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMaximumMatching) : 4 * opt G ≤ 5 * M.verts.ncard := by
  classical
  obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing G
  have hex : ∀ P : ℱ, ∃ mP : G.Subgraph,
      mP.IsMatching ∧ mP.verts ⊆ P.1.verts ∧ 4 * P.1.verts.ncard ≤ 5 * mP.verts.ncard :=
    fun P => exists_matching_of_geFourPath (hℱ.1 P.1 P.2)
  choose mp hmp_m hmp_sub hmp_card using hex
  let s : Finset G.Subgraph := hℱ.finite.toFinset
  let mf : G.Subgraph → G.Subgraph := fun P =>
    if hP : P ∈ ℱ then mp ⟨P, hP⟩ else ⊥
  have hmf_m : ∀ P ∈ s, (mf P).IsMatching := by
    intro P hP
    have hP' : P ∈ ℱ := hℱ.finite.mem_toFinset.mp hP
    simp only [mf, hP', ↓reduceDIte]
    exact hmp_m ⟨P, hP'⟩
  have hmf_sub : ∀ P ∈ s, (mf P).verts ⊆ P.verts := by
    intro P hP
    have hP' : P ∈ ℱ := hℱ.finite.mem_toFinset.mp hP
    simp only [mf, hP', ↓reduceDIte]
    exact hmp_sub ⟨P, hP'⟩
  have hmf_disj : (s : Set G.Subgraph).Pairwise fun P Q => Disjoint (mf P).verts (mf Q).verts := by
    intro P hP Q hQ hne
    have hP' : P ∈ ℱ := hℱ.finite.mem_toFinset.mp hP
    have hQ' : Q ∈ ℱ := hℱ.finite.mem_toFinset.mp hQ
    exact (hℱ.2 hP' hQ' hne).mono (hmf_sub P hP) (hmf_sub Q hQ)
  obtain ⟨hM'_m, hM'_v⟩ := isMatching_sup_finset s mf hmf_m hmf_disj
  have hM'_card : (s.sup mf).verts.ncard = ∑ P ∈ s, (mf P).verts.ncard := by
    rw [hM'_v]
    exact ncard_biUnion_finset_of_pairwiseDisjoint s (fun P => (mf P).verts) hmf_disj
  have hM'_le : (s.sup mf).verts.ncard ≤ M.verts.ncard :=
    (hM.isMatching.isMaximumMatching_iff_ncard_verts.mp hM) (s.sup mf) hM'_m
  have hsum : 4 * opt G ≤ 5 * (s.sup mf).verts.ncard := by
    rw [← hord, hℱ.packingOrder_eq_sum, hM'_card, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have hP' : P ∈ ℱ := hℱ.finite.mem_toFinset.mp hP
    simp only [mf, hP', ↓reduceDIte]
    exact hmp_card ⟨P, hP'⟩
  omega

/-- **Lemma 1 (`lemma01`, `main.tex:267`)**: For any maximum matching `M` of a finite graph `G`,
`|V(M)| ≥ (4 / 5) * opt(G)`. -/
theorem lemma01 [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMaximumMatching) : (4 / 5 : ℝ) * (opt G : ℝ) ≤ (M.verts.ncard : ℝ) := by
  have h := lemma01_nat hM
  have h' : (4 : ℝ) * (opt G : ℝ) ≤ 5 * (M.verts.ncard : ℝ) := by exact_mod_cast h
  linarith

end Lemma01

section CoverAndFactorDefs

variable {V : Type*}

/-- A spanning subgraph `C ≤ G` is a **path-cycle cover** of `G` if every vertex has degree at
most `2` in `C` (`main.tex:223`). -/
def IsPathCycleCover (G : SimpleGraph V) (C : SimpleGraph V) : Prop :=
  C ≤ G ∧ ∀ v : V, (C.neighborSet v).ncard ≤ 2

/-- A spanning subgraph `F ≤ G` is an **`[f, g]`-factor** of `G` if every vertex `v` satisfies
`f v ≤ d_F(v) ≤ g v` (`main.tex:477`). -/
def IsFGFactor (G : SimpleGraph V) (f g : V → ℕ) (F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v : V, f v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ g v

/-- Characterization of `IsPathCycleCover`. -/
theorem isPathCycleCover_iff {G C : SimpleGraph V} :
    IsPathCycleCover G C ↔ C ≤ G ∧ ∀ v : V, (C.neighborSet v).ncard ≤ 2 := by rfl

/-- Characterization of `IsFGFactor`. -/
theorem isFGFactor_iff {G F : SimpleGraph V} {f g : V → ℕ} :
    IsFGFactor G f g F ↔
      F ≤ G ∧ ∀ v : V, f v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ g v := by rfl

end CoverAndFactorDefs

section ApproxRatio

/-- The target approximation ratio `r = (15 + √505) / 20 ≈ 1.87361 < 1.874` (`main.tex:1882`). -/
noncomputable def approxRatio : ℝ := (15 + Real.sqrt 505) / 20

/-- `approxRatio` satisfies the quadratic equation `10 r^2 - 15 r - 7 = 0`. -/
theorem approxRatio_sq_eq : 10 * approxRatio ^ 2 - 15 * approxRatio - 7 = 0 := by
  unfold approxRatio
  have hsq : Real.sqrt 505 ^ 2 = 505 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Lower bound `22.47 < √505`. -/
private theorem sqrt_505_gt : (22.47 : ℝ) < Real.sqrt 505 := by
  have h : (22.47 : ℝ) ^ 2 < 505 := by norm_num
  have hpos : (0 : ℝ) ≤ 22.47 := by norm_num
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 505 by norm_num), Real.sqrt_nonneg 505]

/-- Upper bound `√505 < 22.48`. -/
private theorem sqrt_505_lt : Real.sqrt 505 < (22.48 : ℝ) := by
  have h : (505 : ℝ) < (22.48 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 505 by norm_num), Real.sqrt_nonneg 505]

/-- Upper bound `√505 < 22.5` (equivalently `r < 15 / 8`). -/
private theorem sqrt_505_lt_half : Real.sqrt 505 < (45 / 2 : ℝ) := by
  linarith [sqrt_505_lt]

/-- `0 < approxRatio`. -/
theorem approxRatio_pos : 0 < approxRatio := by
  unfold approxRatio
  linarith [sqrt_505_gt]

/-- `1 < approxRatio`. -/
theorem approxRatio_gt_one : 1 < approxRatio := by
  unfold approxRatio
  linarith [sqrt_505_gt]

/-- `approxRatio < 1.874` (`1874 / 1000`). -/
theorem approxRatio_lt : approxRatio < (1874 / 1000 : ℝ) := by
  unfold approxRatio
  linarith [sqrt_505_lt]

/-- `approxRatio < 15 / 8` (tight bound needed for `𝒦₂ \ 𝒦_{2,c}` and `𝒦₃` in Lemma 19). -/
theorem approxRatio_lt_fifteen_div_eight : approxRatio < (15 / 8 : ℝ) := by
  unfold approxRatio
  linarith [sqrt_505_lt_half]

/-- `35 / 22 < approxRatio` (needed to compare Lemma 18 against `r` in Theorem 1). -/
theorem thirtyFive_div_twentyTwo_lt_approxRatio : (35 / 22 : ℝ) < approxRatio := by
  unfold approxRatio
  linarith [sqrt_505_gt]

/-- `0 < 4 * approxRatio - 6` (sign of the charging weight in Lemma 19). -/
theorem four_mul_approxRatio_sub_six_pos : 0 < 4 * approxRatio - 6 := by
  unfold approxRatio
  linarith [sqrt_505_gt]

/-- `0 < 8 - 4 * approxRatio`. -/
theorem eight_sub_four_mul_approxRatio_pos : 0 < 8 - 4 * approxRatio := by
  linarith [approxRatio_lt_fifteen_div_eight]

/-- The charging identity `(4 r - 6)(5 r - 7) / 7 = 8 - 4 r` from Equation (42) in Lemma 19. -/
theorem charging_identity :
    (4 * approxRatio - 6) * (5 * approxRatio - 7) / 7 = 8 - 4 * approxRatio := by
  have hq := approxRatio_sq_eq
  linarith

end ApproxRatio

end Papers.arxiv_2304_12779
