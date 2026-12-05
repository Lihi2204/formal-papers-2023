module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Sym.Sym2
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!
# Partial Vertex Cover and its unconditional `W[1]`-hardness

This module defines the Partial Vertex Cover decision problem on `Cslib.Complexity.Graph`
(`main.tex:709-711`) and proves unconditionally under standard Lean axioms that it is `W[1]`-hard
with respect to the cover size `t`, via a degree-regularizing pendant reduction from
`Cslib.Complexity.IndependentSet` (`IndependentSet_wHard`).

## Main definitions

* `Papers.arxiv_2305_17598.PartialVertexCoverInstance`,
  `Papers.arxiv_2305_17598.encPartialVertexCover`,
  `Papers.arxiv_2305_17598.PartialVertexCover`.
* `Papers.arxiv_2305_17598.simpleEdges`, `Papers.arxiv_2305_17598.coveredEdges`.
* `Papers.arxiv_2305_17598.independentSetToPVC`.

## Main results

* `Papers.arxiv_2305_17598.fptReducible_IndependentSet_PartialVertexCover`.
* `Papers.arxiv_2305_17598.PartialVertexCover_w1Hard`.
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Partial Vertex Cover and its unconditional `W[1]`-hardness -/

section PartialVertexCover

/-- An instance `(graph, t, s)` of **Partial Vertex Cover** (`main.tex:709-711`): does `graph`
have a set of at most `t` vertices covering at least `s` undirected simple edges? -/
@[ext]
structure PartialVertexCoverInstance where
  /-- The underlying graph. -/
  graph : Graph
  /-- Maximum number of chosen vertices `t`. -/
  t : ℕ
  /-- Minimum number of covered edges `s`. -/
  s : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `PartialVertexCoverInstance`: `(graph, (t, s))`. -/
@[expose] def encPartialVertexCover : PartialVertexCoverInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encGraph (encPair encNat encNat) (x.graph, (x.t, x.s)),
    fun x₁ x₂ h ↦ by
      have h' := (encPair encGraph (encPair encNat encNat)).injective h
      cases x₁; cases x₂; simp_all⟩

private theorem computableInDegree_pvcFields :
    ComputableInDegree (fun x : PartialVertexCoverInstance ↦ (x.graph, (x.t, x.s)))
      encPartialVertexCover (encPair encGraph (encPair encNat encNat)) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `PartialVertexCoverInstance.graph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pvc_graph {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → PartialVertexCoverInstance}
    (h : ComputableInPolyTime g encIn encPartialVertexCover) :
    ComputableInPolyTime (fun a ↦ (g a).graph) encIn encGraph :=
  (ComputableInDegree.fst' computableInDegree_pvcFields).computableInPolyTime.comp h

/-- Projecting `PartialVertexCoverInstance.t` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pvc_t {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → PartialVertexCoverInstance}
    (h : ComputableInPolyTime g encIn encPartialVertexCover) :
    ComputableInPolyTime (fun a ↦ (g a).t) encIn encNat :=
  ((ComputableInDegree.fst' (ComputableInDegree.snd'
    computableInDegree_pvcFields)).computableInPolyTime).comp h

/-- Projecting `PartialVertexCoverInstance.s` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pvc_s {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → PartialVertexCoverInstance}
    (h : ComputableInPolyTime g encIn encPartialVertexCover) :
    ComputableInPolyTime (fun a ↦ (g a).s) encIn encNat :=
  ((ComputableInDegree.snd' (ComputableInDegree.snd'
    computableInDegree_pvcFields)).computableInPolyTime).comp h

/-- Constructing a `PartialVertexCoverInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_pvc_mk {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → Graph} {t s : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encGraph)
    (ht : ComputableInPolyTime t encIn encNat)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun a ↦ PartialVertexCoverInstance.mk (G a) (t a) (s a))
      encIn encPartialVertexCover :=
  (hG.prod (ht.prod hs)).of_enc_eq fun _ ↦ rfl

/-- The finite set of undirected simple edges of `G` between declared vertices. -/
def simpleEdges (G : Graph) : Finset (Sym2 ℕ) :=
  ((G.vertices.toFinset ×ˢ G.vertices.toFinset).filter fun p ↦ G.adjBool p.1 p.2 = true).image
    fun p ↦ s(p.1, p.2)

/-- Membership in `simpleEdges G`. -/
theorem mem_simpleEdges_iff {G : Graph} {e : Sym2 ℕ} :
    e ∈ simpleEdges G ↔
      ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v ∧ e = s(u, v) := by
  simp only [simpleEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hadj⟩, rfl⟩; exact ⟨u, hu, v, hv, hadj, rfl⟩
  · rintro ⟨u, hu, v, hv, hadj, rfl⟩; exact ⟨(u, v), ⟨⟨hu, hv⟩, hadj⟩, rfl⟩

/-- The simple edges of `G` covered by a vertex set `Y`. -/
def coveredEdges (G : Graph) (Y : Finset ℕ) : Finset (Sym2 ℕ) :=
  (simpleEdges G).filter fun e ↦ ∃ v ∈ Y, v ∈ e

/-- Membership in `coveredEdges G Y`. -/
theorem mem_coveredEdges_iff {G : Graph} {Y : Finset ℕ} {e : Sym2 ℕ} :
    e ∈ coveredEdges G Y ↔ e ∈ simpleEdges G ∧ ∃ v ∈ Y, v ∈ e := by
  simp [coveredEdges]

/-- **Partial Vertex Cover** (`main.tex:709-711`): `(G, t, s)` admitting a set `Y` of at most `t`
declared vertices covering at least `s` undirected simple edges of `G`. -/
def PartialVertexCover : Set PartialVertexCoverInstance :=
  {x | ∃ Y ⊆ x.graph.vertices.toFinset, Y.card ≤ x.t ∧ x.s ≤ (coveredEdges x.graph Y).card}

/-- Membership characterization of `PartialVertexCover`. -/
theorem mem_PartialVertexCover_iff {x : PartialVertexCoverInstance} :
    x ∈ PartialVertexCover ↔
      ∃ Y ⊆ x.graph.vertices.toFinset, Y.card ≤ x.t ∧ x.s ≤ (coveredEdges x.graph Y).card :=
  Iff.rfl

/-- Degree of vertex `i` (indexing `G.distinctVertices`) in `G`. -/
private def vertexDeg (G : Graph) (i : ℕ) : ℕ :=
  let V := G.distinctVertices
  ((List.range V.length).filter fun j ↦ G.adjBool (V.getD i 0) (V.getD j 0)).length

/-- Degree-regularizing pendant reduction from `IndependentSet` to `PartialVertexCover`:
relabel the `n` distinct vertices of `G` to `0, …, n - 1`, attach `D - deg(i)` degree-1 pendant
vertices (`D = n + 2`) to each `i < n`, and ask for `≤ k` vertices covering `≥ k * D` edges. -/
def independentSetToPVC (x : IndependentSetInstance) : PartialVertexCoverInstance :=
  let G := x.graph
  let k := x.m
  let V := G.distinctVertices
  let n := V.length
  if decide (k = 0) then ⟨⟨[], []⟩, 0, 0⟩
  else if decide (n < k) then ⟨⟨[], []⟩, 0, 1⟩
  else
    let D := n + 2
    let verts := List.range n ++ (List.range n).flatMap fun i ↦
      (List.range (D - vertexDeg G i)).map fun p ↦ n + i * D + p
    let origEdges := (List.range n).flatMap fun i ↦
      ((List.range n).filter fun j ↦
        decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map (i, ·)
    let pendEdges := (List.range n).flatMap fun i ↦
      (List.range (D - vertexDeg G i)).map fun p ↦ (i, n + i * D + p)
    ⟨⟨verts, origEdges ++ pendEdges⟩, k, k * D⟩

private theorem independentSetToPVC_t_le (x : IndependentSetInstance) :
    (independentSetToPVC x).t ≤ x.m := by
  unfold independentSetToPVC
  dsimp only
  split_ifs <;> simp

private theorem computableInPolyTime_vertexDeg :
    ComputableInPolyTime (fun p : IndependentSetInstance × ℕ ↦ vertexDeg p.1.graph p.2)
      (encPair encIndependentSetInstance encUnary) encUnary := by
  unfold vertexDeg
  have hV : ComputableInPolyTime (fun p : IndependentSetInstance × ℕ ↦ p.1.graph.distinctVertices)
      (encPair encIndependentSetInstance encUnary) (encList encNat) := by fun_prop
  have hVi : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ p.1.graph.distinctVertices.getD p.2 0)
      (encPair encIndependentSetInstance encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hV (by fun_prop) 0
  have hflt : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦
        (List.range p.1.graph.distinctVertices.length).filter fun j ↦
          p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
            (p.1.graph.distinctVertices.getD j 0))
      (encPair encIndependentSetInstance encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
    have hVj : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hV.comp (by fun_prop)) (by fun_prop) 0
    exact Graph.computableInPolyTime_adjBool_comp (by fun_prop) (hVi.comp (by fun_prop)) hVj
  exact (ComputableInPolyTime.length_list encUnary).comp hflt

private theorem computableInPolyTime_independentSetToPVC :
    ComputableInPolyTime independentSetToPVC encIndependentSetInstance encPartialVertexCover := by
  have hG : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph)
      encIndependentSetInstance encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.m)
      encIndependentSetInstance encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := by fun_prop
  have hcond1 : ComputableInPolyTime (fun x : IndependentSetInstance ↦ decide (x.m = 0))
      encIndependentSetInstance encBool := by polytime
  have hcond2 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ decide (x.graph.distinctVertices.length < x.m))
      encIndependentSetInstance encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hk
  have hdeg := computableInPolyTime_vertexDeg
  have hDsub : ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦
        p.1.graph.distinctVertices.length + 2 - vertexDeg p.1.graph p.2)
      (encPair encIndependentSetInstance encUnary) encUnary := by polytime
  have hrange : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ List.range x.graph.distinctVertices.length)
      encIndependentSetInstance (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun x : IndependentSetInstance ↦
          (List.range x.graph.distinctVertices.length).map id)
        encIndependentSetInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encIndependentSetInstance encUnary))
    simpa only [List.map_id] using hmap
  have hverts : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        List.range x.graph.distinctVertices.length ++
          (List.range x.graph.distinctVertices.length).flatMap fun i ↦
            (List.range (x.graph.distinctVertices.length + 2 - vertexDeg x.graph i)).map
              fun p ↦ x.graph.distinctVertices.length +
                i * (x.graph.distinctVertices.length + 2) + p)
      encIndependentSetInstance (encList encNat) := by
    refine ComputableInPolyTime.listAppend' hrange ?_
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hDsub) ?_
    have hnB : ComputableInPolyTime
        (fun z : (IndependentSetInstance × ℕ) × ℕ ↦ z.1.1.graph.distinctVertices.length)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hn.comp (by fun_prop))
    have hiB : ComputableInPolyTime
        (fun z : (IndependentSetInstance × ℕ) × ℕ ↦ z.1.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hpB : ComputableInPolyTime
        (fun z : (IndependentSetInstance × ℕ) × ℕ ↦ z.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    polytime
  have horig : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range x.graph.distinctVertices.length).flatMap fun i ↦
          ((List.range x.graph.distinctVertices.length).filter fun j ↦
            decide (i < j) && x.graph.adjBool (x.graph.distinctVertices.getD i 0)
              (x.graph.distinctVertices.getD j 0)).map (i, ·))
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hVi : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ ↦ p.1.graph.distinctVertices.getD p.2 0)
        (encPair encIndependentSetInstance encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hV.comp (by fun_prop)) (by fun_prop) 0
    have hflt : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ ↦
          (List.range p.1.graph.distinctVertices.length).filter fun j ↦
            decide (p.2 < j) && p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
              (p.1.graph.distinctVertices.getD j 0))
        (encPair encIndependentSetInstance encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
      have hVj : ComputableInPolyTime
          (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph.distinctVertices.getD q.2 0)
          (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (hV.comp (by fun_prop)) (by fun_prop) 0
      exact ComputableInPolyTime.bool_and' (by polytime)
        (Graph.computableInPolyTime_adjBool_comp (by fun_prop) (hVi.comp (by fun_prop)) hVj)
    refine ComputableInPolyTime.mapWithInput hflt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hpend : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range x.graph.distinctVertices.length).flatMap fun i ↦
          (List.range (x.graph.distinctVertices.length + 2 - vertexDeg x.graph i)).map
            fun p ↦ (i, x.graph.distinctVertices.length +
              i * (x.graph.distinctVertices.length + 2) + p))
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hDsub) ?_
    have hnB : ComputableInPolyTime
        (fun z : (IndependentSetInstance × ℕ) × ℕ ↦ z.1.1.graph.distinctVertices.length)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hn.comp (by fun_prop))
    have hiB : ComputableInPolyTime
        (fun z : (IndependentSetInstance × ℕ) × ℕ ↦ z.1.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hpB : ComputableInPolyTime
        (fun z : (IndependentSetInstance × ℕ) × ℕ ↦ z.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    polytime
  have hs : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ x.m * (x.graph.distinctVertices.length + 2))
      encIndependentSetInstance encNat :=
    ComputableInPolyTime.binary_mul' hk
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  unfold independentSetToPVC
  refine ComputableInPolyTime.ite' hcond1
    (.const (⟨⟨[], []⟩, 0, 0⟩ : PartialVertexCoverInstance)) ?_
  refine ComputableInPolyTime.ite' hcond2
    (.const (⟨⟨[], []⟩, 0, 1⟩ : PartialVertexCoverInstance)) ?_
  exact computableInPolyTime_pvc_mk
    (encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' horig hpend)) hk hs

/-- Handshaking / double-counting identity for `coveredEdges`: summing vertex degrees over `Y`
equals summing the number of endpoints in `Y` over all edges covered by `Y`. -/
private theorem sum_incSimpleEdges_eq_sum_covered (G : Graph) (Y : Finset ℕ) :
    ∑ v ∈ Y, ((simpleEdges G).filter (v ∈ ·)).card =
      ∑ e ∈ coveredEdges G Y, (Y.filter (· ∈ e)).card := by
  have h1 : ∑ v ∈ Y, ((simpleEdges G).filter (v ∈ ·)).card =
      ∑ v ∈ Y, ∑ e ∈ coveredEdges G Y, if v ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_coveredEdges_iff]
    exact ⟨fun ⟨he, hve⟩ ↦ ⟨⟨he, v, hv, hve⟩, hve⟩, fun ⟨⟨he, _⟩, hve⟩ ↦ ⟨he, hve⟩⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id]

/-- Correctness of `independentSetToPVC`. -/
private theorem independentSetToPVC_mem_iff (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔ independentSetToPVC x ∈ PartialVertexCover := by
  set G := x.graph
  set k := x.m
  set V := G.distinctVertices
  set n := V.length
  by_cases hk0 : k = 0
  · have hred : independentSetToPVC x = ⟨⟨[], []⟩, 0, 0⟩ := by
      unfold independentSetToPVC; dsimp only; simp [show x.m = 0 from hk0]
    rw [hred, mem_IndependentSet_iff, mem_PartialVertexCover_iff]
    refine ⟨fun _ ↦ ⟨∅, Finset.empty_subset _, by simp, by simp⟩, fun _ ↦ ⟨∅, by simp, ?_⟩⟩
    rw [show x.m = 0 from hk0, SimpleGraph.isNIndepSet_iff]
    exact ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩
  · by_cases hnk : n < k
    · have hred : independentSetToPVC x = ⟨⟨[], []⟩, 0, 1⟩ := by
        unfold independentSetToPVC; dsimp only
        simp [show x.m ≠ 0 from hk0, show x.graph.distinctVertices.length < x.m from hnk]
      rw [hred, mem_IndependentSet_iff, mem_PartialVertexCover_iff]
      constructor
      · rintro ⟨S, hSV, hS⟩
        have hsub : S ⊆ G.vertices.toFinset := fun v hv ↦ List.mem_toFinset.2 (hSV v hv)
        have hle := Finset.card_le_card hsub
        rw [← G.length_distinctVertices, hS.card_eq] at hle
        dsimp only [n, V, k] at hnk
        omega
      · rintro ⟨Y, -, -, hs⟩
        have hce : coveredEdges ⟨[], []⟩ Y = ∅ := by
          ext e; simp [mem_coveredEdges_iff, mem_simpleEdges_iff]
        rw [hce] at hs; simp at hs
    · -- Main case: `1 ≤ k ≤ n`.
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by omega
      set D := n + 2
      set verts := List.range n ++ (List.range n).flatMap fun i ↦
        (List.range (D - vertexDeg G i)).map fun p ↦ n + i * D + p
      set origE := (List.range n).flatMap fun i ↦
        ((List.range n).filter fun j ↦
          decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map (i, ·)
      set pendE := (List.range n).flatMap fun i ↦
        (List.range (D - vertexDeg G i)).map fun p ↦ (i, n + i * D + p)
      set G' : Graph := ⟨verts, origE ++ pendE⟩
      have hred : independentSetToPVC x = ⟨G', k, k * D⟩ := by
        unfold independentSetToPVC; dsimp only
        have h1 : x.m ≠ 0 := hk0
        have h2 : ¬ x.graph.distinctVertices.length < x.m := hnk
        simp [h1, h2, G', verts, origE, pendE, D, G, k, V, n]
      rw [hred, mem_IndependentSet_iff, mem_PartialVertexCover_iff]
      dsimp only
      have hV_get : ∀ i (hi : i < n), V.getD i 0 = V[i]'hi := fun i hi ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hdeg_le : ∀ i, vertexDeg G i ≤ n := fun i ↦
        (List.length_filter_le _ _).trans (by simp [n, V])
      have hdeg_lt_D : ∀ i, vertexDeg G i < D := fun i ↦ by have := hdeg_le i; omega
      have hpend_inj : ∀ {i₁ p₁ i₂ p₂}, p₁ < D → p₂ < D →
          n + i₁ * D + p₁ = n + i₂ * D + p₂ → i₁ = i₂ ∧ p₁ = p₂ := by
        intro i₁ p₁ i₂ p₂ hp₁ hp₂ heq
        have hDpos : 0 < D := by dsimp [D]; omega
        have hmod : D * i₁ + p₁ = D * i₂ + p₂ := by
          rw [mul_comm D i₁, mul_comm D i₂]; omega
        have hi : i₁ = i₂ := by
          have := congrArg (· / D) hmod
          rwa [Nat.mul_add_div hDpos, Nat.mul_add_div hDpos,
            Nat.div_eq_of_lt hp₁, Nat.div_eq_of_lt hp₂, add_zero, add_zero] at this
        exact ⟨hi, by subst hi; omega⟩
      have hmem_verts : ∀ w, w ∈ G'.vertices ↔
          w < n ∨ ∃ i < n, ∃ p < D - vertexDeg G i, w = n + i * D + p := by
        intro w
        simp only [G', verts, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map]
        exact ⟨fun h ↦ h.imp id fun ⟨i, hi, p, hp, eq⟩ ↦ ⟨i, hi, p, hp, eq.symm⟩,
          fun h ↦ h.imp id fun ⟨i, hi, p, hp, eq⟩ ↦ ⟨i, hi, p, hp, eq.symm⟩⟩
      have hmem_origE : ∀ a b, (a, b) ∈ origE ↔
          a < n ∧ b < n ∧ a < b ∧ G.toSimpleGraph.Adj (V.getD a 0) (V.getD b 0) := by
        intro a b
        simp only [origE, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩; exact ⟨hi, hj, hij, hadj⟩
        · rintro ⟨ha, hb, hab, hadj⟩; exact ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
      have hmem_pendE : ∀ a b, (a, b) ∈ pendE ↔
          a < n ∧ ∃ p < D - vertexDeg G a, b = n + a * D + p := by
        intro a b
        simp only [pendE, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨i, hi, p, hp, rfl, rfl⟩; exact ⟨hi, p, hp, rfl⟩
        · rintro ⟨ha, p, hp, rfl⟩; exact ⟨a, ha, p, hp, rfl, rfl⟩
      have hadj_G' : ∀ u v, G'.toSimpleGraph.Adj u v ↔
          (u < n ∧ v < n ∧ G.toSimpleGraph.Adj (V.getD u 0) (V.getD v 0)) ∨
          (u < n ∧ ∃ p < D - vertexDeg G u, v = n + u * D + p) ∨
          (v < n ∧ ∃ p < D - vertexDeg G v, u = n + v * D + p) := by
        intro u v
        rw [Graph.toSimpleGraph_adj]
        simp only [G', List.mem_append, hmem_origE, hmem_pendE]
        constructor
        · rintro ⟨hne, (⟨hu, hv, _, hadj⟩ | ⟨hu, p, hp, rfl⟩) |
            (⟨hv, hu, _, hadj⟩ | ⟨hv, p, hp, rfl⟩)⟩
          · exact Or.inl ⟨hu, hv, hadj⟩
          · exact Or.inr (Or.inl ⟨hu, p, hp, rfl⟩)
          · exact Or.inl ⟨hu, hv, hadj.symm⟩
          · exact Or.inr (Or.inr ⟨hv, p, hp, rfl⟩)
        · rintro (⟨hu, hv, hadj⟩ | ⟨hu, p, hp, rfl⟩ | ⟨hv, p, hp, rfl⟩)
          · have hne : u ≠ v := fun h ↦ (h ▸ hadj).ne rfl
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ⟨hne, Or.inl (Or.inl ⟨hu, hv, hlt, hadj⟩)⟩
            · exact ⟨hne, Or.inr (Or.inl ⟨hv, hu, hgt, hadj.symm⟩)⟩
          · exact ⟨by omega, Or.inl (Or.inr ⟨hu, p, hp, rfl⟩)⟩
          · exact ⟨by omega, Or.inr (Or.inr ⟨hv, p, hp, rfl⟩)⟩
      -- Compute exact degree `((simpleEdges G').filter (w ∈ ·)).card` for every `w ∈ G'.vertices`.
      have hdeg_orig : ∀ i, i < n → ((simpleEdges G').filter (i ∈ ·)).card = D := by
        intro i hi
        let N₁ : Finset ℕ := (Finset.range n).filter fun j ↦ G.adjBool (V.getD i 0) (V.getD j 0)
        let N₂ : Finset ℕ := (Finset.range (D - vertexDeg G i)).image fun p ↦ n + i * D + p
        have hdisj : Disjoint N₁ N₂ := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have h1 : w < n := Finset.mem_range.1 (Finset.mem_filter.1 hw1).1
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw2
          omega
        have himg : (N₁ ∪ N₂).image (fun w ↦ s(i, w)) = (simpleEdges G').filter (i ∈ ·) := by
          ext e
          simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, mem_simpleEdges_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            refine ⟨⟨i, (hmem_verts i).2 (Or.inl hi), w, ?_, ?_, rfl⟩, Sym2.mem_mk_left i w⟩
            · rcases hw with hw1 | hw2
              · exact (hmem_verts w).2 (Or.inl (Finset.mem_range.1 (Finset.mem_filter.1 hw1).1))
              · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw2
                exact (hmem_verts _).2 (Or.inr ⟨i, hi, p, Finset.mem_range.1 hp, rfl⟩)
            · rw [hadj_G']
              rcases hw with hw1 | hw2
              · have := Finset.mem_filter.1 hw1
                exact Or.inl ⟨hi, Finset.mem_range.1 this.1, (G.adjBool_eq_true_iff _ _).1 this.2⟩
              · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw2
                exact Or.inr (Or.inl ⟨hi, p, Finset.mem_range.1 hp, rfl⟩)
          · rintro ⟨⟨u, hu, v, hv, hadj, rfl⟩, hmem⟩
            have hcases := Sym2.mem_iff.1 hmem
            suffices ∃ w, (w ∈ N₁ ∨ w ∈ N₂) ∧ s(i, w) = s(u, v) from this
            have hstep : ∀ w, G'.toSimpleGraph.Adj i w → w ∈ N₁ ∨ w ∈ N₂ := by
              intro w haw
              rw [hadj_G'] at haw
              rcases haw with ⟨_, hw, hadj'⟩ | ⟨_, p, hp, rfl⟩ | ⟨hw, p, hp, heq⟩
              · exact Or.inl (Finset.mem_filter.2
                  ⟨Finset.mem_range.2 hw, (G.adjBool_eq_true_iff _ _).2 hadj'⟩)
              · exact Or.inr (Finset.mem_image.2 ⟨p, Finset.mem_range.2 hp, rfl⟩)
              · omega
            rcases hcases with rfl | rfl
            · exact ⟨v, hstep v hadj, rfl⟩
            · exact ⟨u, hstep u hadj.symm, Sym2.eq_swap⟩
        rw [← himg, Finset.card_image_of_injective _ (fun a b hab ↦ by
          exact (Sym2.eq_iff.1 hab).elim And.right fun h ↦ h.2.trans h.1)]
        rw [Finset.card_union_of_disjoint hdisj]
        have hN₁ : N₁.card = vertexDeg G i := by
          unfold N₁ vertexDeg
          rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
          congr 1; ext j; simp [List.mem_toFinset, V, n]
        have hN₂ : N₂.card = D - vertexDeg G i := by
          unfold N₂
          rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
        rw [hN₁, hN₂]
        have := hdeg_lt_D i; omega
      have hdeg_pend : ∀ i < n, ∀ p < D - vertexDeg G i,
          ((simpleEdges G').filter (n + i * D + p ∈ ·)).card = 1 := by
        intro i hi p hp
        have heq : (simpleEdges G').filter (n + i * D + p ∈ ·) = {s(i, n + i * D + p)} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_simpleEdges_iff]
          constructor
          · rintro ⟨⟨u, -, v, -, hadj, rfl⟩, hmem⟩
            rcases Sym2.mem_iff.1 hmem with rfl | rfl
            · rw [hadj_G'] at hadj
              rcases hadj with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hv, p', hp', heq⟩
              · omega
              · omega
              · obtain ⟨rfl, rfl⟩ := hpend_inj (by omega) (by omega) heq
                exact Sym2.eq_swap
            · rw [hadj_G'] at hadj
              rcases hadj with ⟨-, hv, -⟩ | ⟨hu, p', hp', heq⟩ | ⟨hv, -, -, -⟩
              · omega
              · obtain ⟨rfl, rfl⟩ := hpend_inj (by omega) (by omega) heq
                rfl
              · omega
          · rintro rfl
            refine ⟨⟨i, (hmem_verts i).2 (Or.inl hi), n + i * D + p,
              (hmem_verts _).2 (Or.inr ⟨i, hi, p, hp, rfl⟩), ?_, rfl⟩, Sym2.mem_mk_right _ _⟩
            rw [hadj_G']
            exact Or.inr (Or.inl ⟨hi, p, hp, rfl⟩)
        rw [heq, Finset.card_singleton]
      have hdeg_le_D : ∀ w ∈ G'.vertices, ((simpleEdges G').filter (w ∈ ·)).card ≤ D := by
        intro w hw
        rcases (hmem_verts w).1 hw with hlt | ⟨i, hi, p, hp, rfl⟩
        · rw [hdeg_orig w hlt]
        · rw [hdeg_pend i hi p hp]; omega
      constructor
      · -- Forward: independent set `S` of size `k` in `G` → PVC `Y` of size `k` covering `k * D`.
        rintro ⟨S, hSV, hSind⟩
        rw [SimpleGraph.isNIndepSet_iff] at hSind
        let Y : Finset ℕ := S.image (V.idxOf)
        have hidx_lt : ∀ v ∈ S, V.idxOf v < n := fun v hv ↦
          List.idxOf_lt_length_iff.2 (G.mem_distinctVertices.2 (hSV v hv))
        have hidx_get : ∀ v ∈ S, V.getD (V.idxOf v) 0 = v := fun v hv ↦ by
          rw [hV_get _ (hidx_lt v hv), List.getElem_idxOf]
        have hidx_inj : Set.InjOn V.idxOf (S : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          rw [← hidx_get a ha, ← hidx_get b hb, hab]
        have hYcard : Y.card = k := by
          rw [Finset.card_image_of_injOn hidx_inj, hSind.2]
        have hY_lt : ∀ i ∈ Y, i < n := by
          intro i hi; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hidx_lt v hv
        have hYsub : Y ⊆ G'.vertices.toFinset := fun i hi ↦
          List.mem_toFinset.2 ((hmem_verts i).2 (Or.inl (hY_lt i hi)))
        refine ⟨Y, hYsub, hYcard.le, ?_⟩
        -- Every edge covered by `Y` has EXACTLY 1 endpoint in `Y` because `S` is independent!
        have hcov_one : ∀ e ∈ coveredEdges G' Y, (Y.filter (· ∈ e)).card = 1 := by
          intro e he
          obtain ⟨hse, i, hiY, hie⟩ := mem_coveredEdges_iff.1 he
          obtain ⟨u, -, v, -, hadj, rfl⟩ := mem_simpleEdges_iff.1 hse
          have hsub : Y.filter (· ∈ s(u, v)) ⊆ {i} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_singleton]
            by_contra hne
            have huv : G'.toSimpleGraph.Adj i j := by
              rcases Sym2.mem_iff.1 hie with rfl | rfl <;>
                rcases Sym2.mem_iff.1 hj.2 with rfl | rfl
              · exact (hne rfl).elim
              · exact hadj
              · exact hadj.symm
              · exact (hne rfl).elim
            rw [hadj_G'] at huv
            have hi_lt := hY_lt i hiY
            have hj_lt := hY_lt j hj.1
            rcases huv with ⟨-, -, hadjG⟩ | ⟨-, p, -, heq⟩ | ⟨-, p, -, heq⟩
            · obtain ⟨a, haS, rfl⟩ := Finset.mem_image.1 hiY
              obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.1 hj.1
              rw [hidx_get a haS, hidx_get b hbS] at hadjG
              exact hSind.1 haS hbS (fun h ↦ hne (congrArg V.idxOf h.symm)) hadjG
            · have : n ≤ j := heq ▸ (Nat.le_add_right n _).trans (Nat.le_add_right _ _)
              omega
            · have : n ≤ i := heq ▸ (Nat.le_add_right n _).trans (Nat.le_add_right _ _)
              omega
          exact le_antisymm ((Finset.card_le_card hsub).trans (by simp))
            (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hiY, hie⟩⟩)
        have hsum := sum_incSimpleEdges_eq_sum_covered G' Y
        have hR : ∑ e ∈ coveredEdges G' Y, (Y.filter (· ∈ e)).card = (coveredEdges G' Y).card := by
          rw [Finset.sum_congr rfl hcov_one, Finset.sum_const, smul_eq_mul, mul_one]
        have hL : ∑ i ∈ Y, ((simpleEdges G').filter (i ∈ ·)).card = k * D := by
          rw [Finset.sum_congr rfl fun i hi ↦ hdeg_orig i (hY_lt i hi), Finset.sum_const,
            smul_eq_mul, hYcard]
        omega
      · -- Backward: PVC `Y` of size `≤ k` covering `≥ k * D` edges → independent set of size `k`.
        rintro ⟨Y, hYsub, hYk, hYcov⟩
        have h1 : (coveredEdges G' Y).card ≤ ∑ e ∈ coveredEdges G' Y, (Y.filter (· ∈ e)).card := by
          calc (coveredEdges G' Y).card = ∑ _e ∈ coveredEdges G' Y, 1 := by simp
            _ ≤ ∑ e ∈ coveredEdges G' Y, (Y.filter (· ∈ e)).card :=
              Finset.sum_le_sum fun e he ↦ by
                obtain ⟨-, v, hvY, hve⟩ := mem_coveredEdges_iff.1 he
                exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvY, hve⟩⟩
        have h2 : ∑ v ∈ Y, ((simpleEdges G').filter (v ∈ ·)).card ≤ Y.card * D := by
          calc ∑ v ∈ Y, ((simpleEdges G').filter (v ∈ ·)).card
              ≤ ∑ _v ∈ Y, D :=
                Finset.sum_le_sum fun v hv ↦ hdeg_le_D v (List.mem_toFinset.1 (hYsub hv))
            _ = Y.card * D := by rw [Finset.sum_const, smul_eq_mul]
        have h3 : Y.card * D ≤ k * D := Nat.mul_le_mul_right D hYk
        have hsum := sum_incSimpleEdges_eq_sum_covered G' Y
        have hYcard : Y.card = k := by
          have : Y.card * D = k * D := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) this
        have hdeg_eq : ∀ v ∈ Y, ((simpleEdges G').filter (v ∈ ·)).card = D := by
          have hseq : ∑ v ∈ Y, ((simpleEdges G').filter (v ∈ ·)).card = ∑ _v ∈ Y, D := by
            rw [Finset.sum_const, smul_eq_mul, hYcard]; omega
          exact (Finset.sum_eq_sum_iff_of_le fun v hv ↦
            hdeg_le_D v (List.mem_toFinset.1 (hYsub hv))).1 hseq
        have hcov_eq : ∀ e ∈ coveredEdges G' Y, (Y.filter (· ∈ e)).card = 1 := by
          have hseq : ∑ _e ∈ coveredEdges G' Y, 1 =
              ∑ e ∈ coveredEdges G' Y, (Y.filter (· ∈ e)).card := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one]; omega
          intro e he
          exact ((Finset.sum_eq_sum_iff_of_le fun e' he' ↦ by
            obtain ⟨-, v, hvY, hve'⟩ := mem_coveredEdges_iff.1 he'
            exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvY, hve'⟩⟩).1 hseq e he).symm
        have hY_lt : ∀ i ∈ Y, i < n := by
          intro i hi
          rcases (hmem_verts i).1 (List.mem_toFinset.1 (hYsub hi)) with hlt | ⟨a, ha, p, hp, rfl⟩
          · exact hlt
          · have h1' := hdeg_pend a ha p hp
            have hD' := hdeg_eq _ hi
            omega
        let S : Finset ℕ := Y.image fun i ↦ V.getD i 0
        have hinj : Set.InjOn (fun i ↦ V.getD i 0) (Y : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          rw [hV_get a (hY_lt a ha), hV_get b (hY_lt b hb)] at hab
          exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 hab
        refine ⟨S, fun v hv ↦ ?_, (SimpleGraph.isNIndepSet_iff ..).2 ⟨?_, ?_⟩⟩
        · obtain ⟨i, hiY, rfl⟩ := Finset.mem_image.1 hv
          rw [hV_get i (hY_lt i hiY)]
          exact G.mem_distinctVertices.1 (List.getElem_mem (hY_lt i hiY))
        · intro u hu v hv huv hadjG
          obtain ⟨i, hiY, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨j, hjY, rfl⟩ := Finset.mem_image.1 hv
          have hij : i ≠ j := fun h ↦ huv (congrArg (fun t ↦ V.getD t 0) h)
          have hadj' : G'.toSimpleGraph.Adj i j :=
            (hadj_G' i j).2 (Or.inl ⟨hY_lt i hiY, hY_lt j hjY, hadjG⟩)
          have hse : s(i, j) ∈ simpleEdges G' :=
            mem_simpleEdges_iff.2 ⟨i, (hmem_verts i).2 (Or.inl (hY_lt i hiY)),
              j, (hmem_verts j).2 (Or.inl (hY_lt j hjY)), hadj', rfl⟩
          have hce : s(i, j) ∈ coveredEdges G' Y :=
            mem_coveredEdges_iff.2 ⟨hse, i, hiY, Sym2.mem_mk_left i j⟩
          have htwo : 2 ≤ (Y.filter (· ∈ s(i, j))).card := by
            have hsub : ({i, j} : Finset ℕ) ⊆ Y.filter (· ∈ s(i, j)) := by
              intro w hw
              rcases Finset.mem_insert.1 hw with rfl | hw'
              · exact Finset.mem_filter.2 ⟨hiY, Sym2.mem_mk_left _ _⟩
              · rw [Finset.mem_singleton.1 hw']
                exact Finset.mem_filter.2 ⟨hjY, Sym2.mem_mk_right _ _⟩
            exact (by rw [Finset.card_pair hij] : 2 = ({i, j} : Finset ℕ).card).trans_le
              (Finset.card_le_card hsub)
          have hone := hcov_eq s(i, j) hce
          omega
        · rw [Finset.card_image_of_injOn hinj, hYcard]

/-- `IndependentSet` fpt-reduces to `PartialVertexCover` parameterized by `t`. -/
theorem fptReducible_IndependentSet_PartialVertexCover :
    FPTReducible encIndependentSetInstance encPartialVertexCover (·.m)
      PartialVertexCoverInstance.t IndependentSet PartialVertexCover :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_independentSetToPVC
    (h := id) independentSetToPVC_t_le independentSetToPVC_mem_iff

/-- **`PartialVertexCover` is `W[1]`-hard** with respect to `t` (unconditionally under standard
Lean axioms, via `Cslib.Complexity.IndependentSet_wHard`). -/
theorem PartialVertexCover_w1Hard :
    WHard 1 encPartialVertexCover PartialVertexCoverInstance.t PartialVertexCover :=
  IndependentSet_wHard.trans fptReducible_IndependentSet_PartialVertexCover

end PartialVertexCover

end Papers.arxiv_2305_17598
