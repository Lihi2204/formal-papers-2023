module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2302_02586.OptLENP
public import Papers.arxiv_2302_02586.ReductionLower
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.SelectDistinct
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of `OptLE` (`Theorem 3`)

This module completes the proof of `Theorem 3` of `arXiv:2302.02586` (Section 3):
the decision problem `OptLE` (`Problem 2`) is NP-complete.

Given an arbitrary `Cslib.Complexity.VertexCoverInstance` `(G, k)`, we normalize `G` in polynomial
time into a `NormGraph` on vertex set `{0, ..., n - 1}` (`n = G.distinctVertices.length`) with
deduplicated canonically oriented edges `normEdgesOfGraph G`, construct the reduction instance
`(W_G, 13n + 22m + k)` (or a fixed no-instance `([0], 0)` when `k > n`), prove membership
equivalence via `optLZEndSize_reductionWord`, prove polynomial-time computability of the map,
and conclude `NPComplete encOptLEInstance OptLE` by transferring hardness from
`Cslib.Complexity.VertexCover_npComplete`.

## Main definitions

* `Papers.arxiv_2302_02586.normEdgesOfGraph`: deduplicated, canonically oriented normalized edge
  list of a `Cslib.Complexity.Graph`.
* `Papers.arxiv_2302_02586.normGraphOfGraph`: the `NormGraph` associated to a
  `Cslib.Complexity.Graph`.
* `Papers.arxiv_2302_02586.vertexCoverToOptLE`: polynomial-time many-one reduction from
  `Cslib.Complexity.VertexCover` to `OptLE`.

## Main results

* `Papers.arxiv_2302_02586.vertexCoverToOptLE_mem_iff`: membership equivalence
  `vertexCoverToOptLE x ∈ OptLE ↔ x ∈ Cslib.Complexity.VertexCover`.
* `Papers.arxiv_2302_02586.computableInPolyTime_vertexCoverToOptLE`: `vertexCoverToOptLE` is
  computable in polynomial time.
* `Papers.arxiv_2302_02586.polyTimeReducible_vertexCover_optLE`:
  `PolyTimeReducible encVertexCoverInstance encOptLEInstance Cslib.Complexity.VertexCover OptLE`.
* `Papers.arxiv_2302_02586.OptLE_npHard`: `NPHard encOptLEInstance OptLE`.
* `Papers.arxiv_2302_02586.OptLE_npComplete`: `NPComplete encOptLEInstance OptLE` (`Theorem 3`).
-/

public section

namespace Papers.arxiv_2302_02586

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable Graph Normalization -/

/-- Canonically oriented `(min, max)` index pairs of all non-loop declared edges of `G`. -/
def rawNormEdges (G : Graph) : List (ℕ × ℕ) :=
  ((VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2)).map fun e =>
    (min (G.distinctVertices.idxOf e.1) (G.distinctVertices.idxOf e.2),
      max (G.distinctVertices.idxOf e.1) (G.distinctVertices.idxOf e.2))

/-- Deduplicated canonically oriented edge list on `{0, ..., G.distinctVertices.length - 1}`. -/
def normEdgesOfGraph (G : Graph) : List (ℕ × ℕ) :=
  selectDistinct (rawNormEdges G) (List.replicate (rawNormEdges G).length true)

private theorem mem_rawNormEdges_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ rawNormEdges G ↔
      ∃ u v : ℕ, (u, v) ∈ G.edges ∧ u ∈ G.vertices ∧ v ∈ G.vertices ∧ u ≠ v ∧
        e = (min (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v),
          max (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v)) := by
  simp only [rawNormEdges, List.mem_map, List.mem_filter, VertexCover.mem_declaredEdges,
    decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨he, hu, hv⟩, hne⟩, rfl⟩
    exact ⟨u, v, he, hu, hv, hne, rfl⟩
  · rintro ⟨u, v, he, hu, hv, hne, rfl⟩
    exact ⟨u, v, ⟨⟨he, hu, hv⟩, hne⟩, rfl⟩

private theorem mem_normEdgesOfGraph_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ normEdgesOfGraph G ↔
      ∃ u v : ℕ, (u, v) ∈ G.edges ∧ u ∈ G.vertices ∧ v ∈ G.vertices ∧ u ≠ v ∧
        e = (min (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v),
          max (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v)) := by
  rw [normEdgesOfGraph, mem_selectDistinct_replicate, mem_rawNormEdges_iff]

/-- The normalized simple graph on `{0, ..., G.distinctVertices.length - 1}` corresponding to a
`Cslib.Complexity.Graph`. -/
def normGraphOfGraph (G : Graph) : NormGraph where
  numVerts := G.distinctVertices.length
  edges := normEdgesOfGraph G
  edges_nodup := nodup_selectDistinct _ _
  edges_lt := by
    intro e he
    obtain ⟨u, v, _, hu, hv, hne, rfl⟩ := mem_normEdgesOfGraph_iff.mp he
    have hu' : u ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hu
    have hv' : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
    have ha : G.distinctVertices.idxOf u < G.distinctVertices.length :=
      List.idxOf_lt_length_of_mem hu'
    have hb : G.distinctVertices.idxOf v < G.distinctVertices.length :=
      List.idxOf_lt_length_of_mem hv'
    have hab : G.distinctVertices.idxOf u ≠ G.distinctVertices.idxOf v := by
      intro heq
      have h1 : G.distinctVertices[G.distinctVertices.idxOf u]'ha = u := List.getElem_idxOf ha
      have h2 : G.distinctVertices[G.distinctVertices.idxOf v]'hb = v := List.getElem_idxOf hb
      have h3 : G.distinctVertices[G.distinctVertices.idxOf u]'ha =
          G.distinctVertices[G.distinctVertices.idxOf v]'hb := by congr 1
      exact hne (h1.symm.trans (h3.trans h2))
    omega

/-- Vertex cover equivalence between `normGraphOfGraph G` and `G` (matching the characterization in
`Cslib.Complexity.mem_VertexCover_iff_exists_card_le`). -/
theorem normVertexCoverNum_normGraphOfGraph_le_iff (G : Graph) (k : ℕ) :
    normVertexCoverNum (normGraphOfGraph G) ≤ k ↔
      ∃ S : Finset ℕ,
        (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k := by
  rw [normVertexCoverNum_le_iff]
  constructor
  · rintro ⟨U, hU, hcard⟩
    refine ⟨U.image (fun i => G.distinctVertices.getD i 0), ?_, ?_,
      Finset.card_image_le.trans hcard⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hilt : i < G.distinctVertices.length := hU.1 i hi
      rw [List.getD_eq_getElem _ _ hilt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
    · intro u hu v hv hadj
      rw [Graph.toSimpleGraph_adj] at hadj
      obtain ⟨hne, hdir⟩ := hadj
      have hu' : u ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hu
      have hv' : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
      have hau : G.distinctVertices.idxOf u < G.distinctVertices.length :=
        List.idxOf_lt_length_of_mem hu'
      have hbv : G.distinctVertices.idxOf v < G.distinctVertices.length :=
        List.idxOf_lt_length_of_mem hv'
      have he_mem :
          (min (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v),
            max (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v)) ∈
            (normGraphOfGraph G).edges := by
        change _ ∈ normEdgesOfGraph G
        rw [mem_normEdgesOfGraph_iff]
        rcases hdir with huv | hvu
        · exact ⟨u, v, huv, hu, hv, hne, rfl⟩
        · exact ⟨v, u, hvu, hv, hu, hne.symm, by rw [min_comm, max_comm]⟩
      have hcov := hU.2 _ he_mem
      have hor : G.distinctVertices.idxOf u ∈ U ∨ G.distinctVertices.idxOf v ∈ U := by
        rcases le_total (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v) with hle | hle
        · rwa [min_eq_left hle, max_eq_right hle] at hcov
        · rw [min_eq_right hle, max_eq_left hle] at hcov
          exact hcov.symm
      rcases hor with huU | hvU
      · left
        refine Finset.mem_image.mpr ⟨G.distinctVertices.idxOf u, huU, ?_⟩
        rw [List.getD_eq_getElem _ _ hau, List.getElem_idxOf hau]
      · right
        refine Finset.mem_image.mpr ⟨G.distinctVertices.idxOf v, hvU, ?_⟩
        rw [List.getD_eq_getElem _ _ hbv, List.getElem_idxOf hbv]
  · rintro ⟨S, hSV, hS, hcard⟩
    refine ⟨S.image (fun v => G.distinctVertices.idxOf v), ⟨?_, ?_⟩,
      Finset.card_image_le.trans hcard⟩
    · intro i hi
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hi
      exact List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (hSV v hvS))
    · intro e he
      obtain ⟨u, v, huv, hu, hv, hne, rfl⟩ := mem_normEdgesOfGraph_iff.mp he
      have hadj : G.toSimpleGraph.Adj u v :=
        Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl huv⟩
      have hcov : G.distinctVertices.idxOf u ∈ S.image (fun w => G.distinctVertices.idxOf w) ∨
          G.distinctVertices.idxOf v ∈ S.image (fun w => G.distinctVertices.idxOf w) := by
        rcases hS u hu v hv hadj with huS | hvS
        · exact Or.inl (Finset.mem_image_of_mem _ huS)
        · exact Or.inr (Finset.mem_image_of_mem _ hvS)
      rcases le_total (G.distinctVertices.idxOf u) (G.distinctVertices.idxOf v) with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hcov
      · simpa [min_eq_right hle, max_eq_left hle] using hcov.symm

/-! ### The Reduction Map `vertexCoverToOptLE` and Membership Equivalence -/

/-- Polynomial-time many-one reduction from `Cslib.Complexity.VertexCover` to `OptLE`
(`arXiv:2302.02586`, Section 3). When `x.k ≤ |V(G)|`, emits `(W_G, 13n + 22m + k)`; otherwise
emits the canonical no-instance `([0], 0)`. -/
def vertexCoverToOptLE (x : VertexCoverInstance) : OptLEInstance :=
  let n := x.graph.distinctVertices.length
  let es := normEdgesOfGraph x.graph
  if decide (x.k ≤ n) then
    ⟨reductionWordRaw n es, 13 * n + 22 * es.length + x.k⟩
  else
    ⟨[0], 0⟩

private theorem not_mem_optLE_singleton_zero : (⟨[0], 0⟩ : OptLEInstance) ∉ OptLE := by
  rintro ⟨qs, hqs, hlen⟩
  have hnil : qs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  have hflat := hqs.1
  rw [hnil] at hflat
  simp at hflat

/-- **Correctness of the reduction (`arXiv:2302.02586`, Section 3)**:
`vertexCoverToOptLE x ∈ OptLE ↔ x ∈ Cslib.Complexity.VertexCover`. -/
theorem vertexCoverToOptLE_mem_iff (x : VertexCoverInstance) :
    vertexCoverToOptLE x ∈ OptLE ↔ x ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices,
    ← normVertexCoverNum_normGraphOfGraph_le_iff]
  unfold vertexCoverToOptLE
  by_cases hk : x.k ≤ x.graph.distinctVertices.length
  · simp only [decide_eq_true hk, ↓reduceIte, mem_OptLE_iff]
    change optLZEndSize (reductionWord (normGraphOfGraph x.graph)) ≤
      13 * (normGraphOfGraph x.graph).numVerts + 22 * (normGraphOfGraph x.graph).edges.length +
        x.k ↔ _
    rw [optLZEndSize_reductionWord]
    constructor
    · intro h; exact ⟨hk, by omega⟩
    · rintro ⟨_, h⟩; omega
  · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte, not_mem_optLE_singleton_zero,
      false_iff, not_and]
    intro h; exact absurd h hk

/-! ### Polynomial-Time Computability of `vertexCoverToOptLE` -/

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (h : ∀ x, f x = g x) (hf : ComputableInPolyTime f encIn encOut) :
    ComputableInPolyTime g encIn encOut :=
  (funext h) ▸ hf

private theorem poly_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} {l : γ → List α}
    (ha : ComputableInPolyTime a encIn encA)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => a x :: l x) encIn (encList encA) :=
  (cons encA).comp (ha.prod hl)

private theorem poly_append {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l₁ l₂ : γ → List α}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (listAppend encA).comp (h₁.prod h₂)

private theorem poly_list1 {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a : γ → α} (ha : ComputableInPolyTime a encIn encA) :
    ComputableInPolyTime (fun x => [a x]) encIn (encList encA) :=
  poly_cons ha (const [])

private theorem poly_list3 {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a b c : γ → α}
    (ha : ComputableInPolyTime a encIn encA)
    (hb : ComputableInPolyTime b encIn encA)
    (hc : ComputableInPolyTime c encIn encA) :
    ComputableInPolyTime (fun x => [a x, b x, c x]) encIn (encList encA) :=
  poly_cons ha (poly_cons hb (poly_list1 hc))

private theorem poly_list4 {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a b c d : γ → α}
    (ha : ComputableInPolyTime a encIn encA)
    (hb : ComputableInPolyTime b encIn encA)
    (hc : ComputableInPolyTime c encIn encA)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => [a x, b x, c x, d x]) encIn (encList encA) :=
  poly_cons ha (poly_list3 hb hc hd)

private theorem poly_list5 {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a b c d e : γ → α}
    (ha : ComputableInPolyTime a encIn encA)
    (hb : ComputableInPolyTime b encIn encA)
    (hc : ComputableInPolyTime c encIn encA)
    (hd : ComputableInPolyTime d encIn encA)
    (he : ComputableInPolyTime e encIn encA) :
    ComputableInPolyTime (fun x => [a x, b x, c x, d x, e x]) encIn (encList encA) :=
  poly_cons ha (poly_list4 hb hc hd he)

private theorem poly_list6 {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {a b c d e f : γ → α}
    (ha : ComputableInPolyTime a encIn encA)
    (hb : ComputableInPolyTime b encIn encA)
    (hc : ComputableInPolyTime c encIn encA)
    (hd : ComputableInPolyTime d encIn encA)
    (he : ComputableInPolyTime e encIn encA)
    (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => [a x, b x, c x, d x, e x, f x]) encIn (encList encA) :=
  poly_cons ha (poly_list5 hb hc hd he hf)

private theorem poly_symVertex {γ : Type} {enc : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => symVertex (i x)) enc encNat :=
  unary_to_binary.comp (unary_add' (unary_mul' (const 4) hi) (const 1))

private theorem poly_symEdge {γ : Type} {enc : γ ↪ List Bool} {j : γ → ℕ}
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => symEdge (j x)) enc encNat :=
  unary_to_binary.comp (unary_add' (unary_mul' (const 4) hj) (const 2))

private theorem poly_symHash {γ : Type} {enc : γ ↪ List Bool} {B i j tag : γ → ℕ}
    (hB : ComputableInPolyTime B enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (htag : ComputableInPolyTime tag enc encUnary) :
    ComputableInPolyTime (fun x => symHash (B x) (i x) (j x) (tag x)) enc encNat :=
  unary_to_binary.comp (unary_add' (unary_mul' (const 4)
    (unary_add' (unary_mul' (const 8) (unary_add' (unary_mul' hB hi) hj)) htag)) (const 3))

private theorem computableInPolyTime_rawNormEdges :
    ComputableInPolyTime rawNormEdges encGraph (encList (encPair encUnary encUnary)) := by
  unfold rawNormEdges
  have hfilt : ComputableInPolyTime
      (fun G : Graph => (VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2))
      encGraph (encList (encPair encNat encNat)) := by
    refine filterWithInput (encA := encPair encNat encNat) (by fun_prop) ?_
    exact decide_ne (by fun_prop) (by fun_prop)
  refine mapWithInput (encA := encPair encNat encNat) (encB := encPair encUnary encUnary) hfilt ?_
  have hV : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices)
      (encPair encGraph (encPair encNat encNat)) (encList encNat) := by fun_prop
  have ha : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.idxOf p.2.1)
      (encPair encGraph (encPair encNat encNat)) encUnary :=
    idxOfWithInput hV (by fun_prop)
  have hb : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.idxOf p.2.2)
      (encPair encGraph (encPair encNat encNat)) encUnary :=
    idxOfWithInput hV (by fun_prop)
  exact (unary_min.comp (ha.prod hb)).prod (unary_max.comp (ha.prod hb))

private theorem computableInPolyTime_normEdgesOfGraph :
    ComputableInPolyTime normEdgesOfGraph encGraph (encList (encPair encUnary encUnary)) := by
  unfold normEdgesOfGraph
  have hraw := computableInPolyTime_rawNormEdges
  have hlen : ComputableInPolyTime (fun G : Graph => (rawNormEdges G).length) encGraph encUnary :=
    (length (encPair encUnary encUnary)).comp hraw
  have hrep : ComputableInPolyTime (fun G : Graph => List.replicate (rawNormEdges G).length true)
      encGraph encBits :=
    (bitsReplicate true).comp hlen
  exact (computableInPolyTime_selectDistinct (encPair encUnary encUnary)).comp (hraw.prod hrep)

private theorem computableInPolyTime_incEdgeIndices :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => incEdgeIndices p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) encUnary) (encList encUnary) := by
  let encE := encPair encUnary encUnary
  let encIn := encPair (encList encE) encUnary
  have hrange : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => List.range p.1.length)
      encIn (encList encUnary) :=
    range.comp ((length encE).comp (fst _ _))
  refine poly_congr (fun _ => rfl) (filterWithInput (encA := encUnary) hrange ?_)
  have he : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1.getD q.2 (0, 0))
      (encPair encIn encUnary) encE :=
    listGetDWithInput ((fst _ _).comp (fst _ _)) (snd _ _) (0, 0)
  have he1 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => (q.1.1.getD q.2 (0, 0)).1)
      (encPair encIn encUnary) encUnary := (fst _ _).comp he
  have he2 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => (q.1.1.getD q.2 (0, 0)).2)
      (encPair encIn encUnary) encUnary := (snd _ _).comp he
  have hi : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.2)
      (encPair encIn encUnary) encUnary := (snd _ _).comp (fst _ _)
  exact decide_or (decide_eq' he1 hi) (decide_eq' he2 hi)

private theorem computableInPolyTime_blockRBody :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => blockRBody p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) encUnary) (encList encNat) := by
  let encE := encPair encUnary encUnary
  let encIn := encPair (encList encE) encUnary
  have hi : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hvi : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => symVertex p.2) encIn encNat :=
    poly_symVertex hi
  have hpre : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        [symVertex p.2, symVertex p.2, symVertex p.2, symVertex p.2, symDollar])
      encIn (encList encNat) :=
    poly_list5 hvi hvi hvi hvi (const symDollar)
  have hmid : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        (incEdgeIndices p.1 p.2).flatMap fun j =>
          [symEdge j, symEdge j, symEdge j, symVertex p.2, symVertex p.2, symDollar])
      encIn (encList encNat) := by
    refine flatMapWithInput (encA := encUnary) (encB := encNat)
      computableInPolyTime_incEdgeIndices ?_
    have hj : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => symEdge q.2)
        (encPair encIn encUnary) encNat := poly_symEdge (snd _ _)
    have hvi' : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => symVertex q.1.2)
        (encPair encIn encUnary) encNat := poly_symVertex (hi.comp (fst _ _))
    exact poly_list6 hj hj hj hvi' hvi' (const symDollar)
  exact poly_congr (fun _ => rfl) (poly_append (poly_append hpre hmid) (const [symDollar]))

private theorem computableInPolyTime_chunksPFor :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => chunksPFor p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) encUnary)
      (encList (encPair (encList encNat) encNat)) := by
  let encE := encPair encUnary encUnary
  let encIn := encPair (encList encE) encUnary
  let encC := encPair (encList encNat) encNat
  have hi : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hB : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.length + 1) encIn encUnary :=
    unary_add' ((length encE).comp (fst _ _)) (const 1)
  have hvi := poly_symVertex hi
  have hc0 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        ([symVertex p.2, symVertex p.2, symVertex p.2], symHash (p.1.length + 1) p.2 0 0))
      encIn encC :=
    (poly_list3 hvi hvi hvi).prod (poly_symHash hB hi (const 0) (const 0))
  have hc1 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        ([symVertex p.2, symVertex p.2, symDollar], symHash (p.1.length + 1) p.2 0 1))
      encIn encC :=
    (poly_list3 hvi hvi (const symDollar)).prod (poly_symHash hB hi (const 0) (const 1))
  have hc2 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        ([symVertex p.2, symDollar, symDollar], symHash (p.1.length + 1) p.2 0 2))
      encIn encC :=
    (poly_list3 hvi (const symDollar) (const symDollar)).prod
      (poly_symHash hB hi (const 0) (const 2))
  have hH : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        [([symVertex p.2, symVertex p.2, symVertex p.2], symHash (p.1.length + 1) p.2 0 0),
          ([symVertex p.2, symVertex p.2, symDollar], symHash (p.1.length + 1) p.2 0 1),
          ([symVertex p.2, symDollar, symDollar], symHash (p.1.length + 1) p.2 0 2)])
      encIn (encList encC) :=
    poly_list3 hc0 hc1 hc2
  have hX : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        (incEdgeIndices p.1 p.2).map fun j =>
          ([symVertex p.2, symDollar, symEdge j], symHash (p.1.length + 1) p.2 j 3))
      encIn (encList encC) := by
    refine mapWithInput (encA := encUnary) (encB := encC) computableInPolyTime_incEdgeIndices ?_
    have hfst : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1)
        (encPair encIn encUnary) encIn := fst encIn encUnary
    have hsnd : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.2)
        (encPair encIn encUnary) encUnary := snd encIn encUnary
    have hvi' := poly_symVertex (hi.comp hfst)
    have hej := poly_symEdge hsnd
    have hh := poly_symHash (hB.comp hfst) (hi.comp hfst) hsnd (const 3)
    exact (poly_list3 hvi' (const symDollar) hej).prod hh
  have hY : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        (incEdgeIndices p.1 p.2).map fun j =>
          ([symEdge j, symEdge j, symVertex p.2], symHash (p.1.length + 1) p.2 j 4))
      encIn (encList encC) := by
    refine mapWithInput (encA := encUnary) (encB := encC) computableInPolyTime_incEdgeIndices ?_
    have hfst : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1)
        (encPair encIn encUnary) encIn := fst encIn encUnary
    have hsnd : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.2)
        (encPair encIn encUnary) encUnary := snd encIn encUnary
    have hvi' := poly_symVertex (hi.comp hfst)
    have hej := poly_symEdge hsnd
    have hh := poly_symHash (hB.comp hfst) (hi.comp hfst) hsnd (const 4)
    exact (poly_list3 hej hej hvi').prod hh
  exact poly_congr (fun _ => rfl) (poly_append (poly_append hH hX) hY)

private theorem computableInPolyTime_chunksP :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => chunksP p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair (encList encNat) encNat)) := by
  let encE := encPair encUnary encUnary
  let encIn := encPair encUnary (encList encE)
  let encC := encPair (encList encNat) encNat
  have hn : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encIn encUnary :=
    fst encUnary (encList encE)
  have hes : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encIn (encList encE) :=
    snd encUnary (encList encE)
  have hrange : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1)
      encIn (encList encUnary) :=
    poly_congr (fun _ => rfl) (range.comp hn)
  have hfst := fst encIn encUnary
  have hsnd := snd encIn encUnary
  have harg : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => (q.1.2, q.2))
      (encPair encIn encUnary) (encPair (encList encE) encUnary) :=
    poly_congr (fun _ => rfl) ((hes.comp hfst).prod hsnd)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => chunksPFor q.1.2 q.2)
      (encPair encIn encUnary) (encList encC) :=
    poly_congr (fun q => by simp only [Function.comp_apply])
      (computableInPolyTime_chunksPFor.comp harg)
  exact poly_congr (fun p => rfl)
    (flatMapWithInput (encA := encUnary) (encB := encC) hrange hbody)

private theorem computableInPolyTime_chunksQ :
    ComputableInPolyTime (fun es : List (ℕ × ℕ) => chunksQ es)
      (encList (encPair encUnary encUnary))
      (encList (encPair (encList encNat) encNat)) := by
  let encE := encPair encUnary encUnary
  let encIn := encList encE
  let encC := encPair (encList encNat) encNat
  have hm : ComputableInPolyTime (fun es : List (ℕ × ℕ) => es.length) encIn encUnary :=
    length encE
  have hB : ComputableInPolyTime (fun es : List (ℕ × ℕ) => es.length + 1) encIn encUnary :=
    unary_add' hm (const 1)
  refine poly_congr (fun _ => rfl)
    (mapWithInput (encA := encUnary) (encB := encC) (range.comp hm) ?_)
  have hfst := fst encIn encUnary
  have hsnd := snd encIn encUnary
  have hej := poly_symEdge hsnd
  have hh := poly_symHash (hB.comp hfst) (const 0) hsnd (const 5)
  exact (poly_list3 hej hej hej).prod hh

private theorem computableInPolyTime_chunksR :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => chunksR p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair (encList encNat) encNat)) := by
  let encE := encPair encUnary encUnary
  let encIn := encPair encUnary (encList encE)
  let encC := encPair (encList encNat) encNat
  have hn := fst encUnary (encList encE)
  have hes := snd encUnary (encList encE)
  have hB : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2.length + 1) encIn encUnary :=
    unary_add' ((length encE).comp hes) (const 1)
  refine poly_congr (fun _ => rfl)
    (mapWithInput (encA := encUnary) (encB := encC) (range.comp hn) ?_)
  have hfst := fst encIn encUnary
  have hsnd := snd encIn encUnary
  have hbody := computableInPolyTime_blockRBody.comp ((hes.comp hfst).prod hsnd)
  have hh := poly_symHash (hB.comp hfst) hsnd (const 0) (const 6)
  exact hbody.prod hh

private theorem computableInPolyTime_chunksS :
    ComputableInPolyTime (fun es : List (ℕ × ℕ) => chunksS es)
      (encList (encPair encUnary encUnary))
      (encList (encPair (encList encNat) encNat)) := by
  let encE := encPair encUnary encUnary
  let encIn := encList encE
  let encC := encPair (encList encNat) encNat
  have hm : ComputableInPolyTime (fun es : List (ℕ × ℕ) => es.length) encIn encUnary :=
    length encE
  have hB : ComputableInPolyTime (fun es : List (ℕ × ℕ) => es.length + 1) encIn encUnary :=
    unary_add' hm (const 1)
  refine poly_congr (fun _ => rfl)
    (mapWithInput (encA := encUnary) (encB := encC) (range.comp hm) ?_)
  have hfst := fst encIn encUnary
  have hsnd := snd encIn encUnary
  have hej := poly_symEdge hsnd
  have hh := poly_symHash (hB.comp hfst) (const 0) hsnd (const 7)
  exact (poly_list4 (const symDollar) hej hej hej).prod hh

private theorem computableInPolyTime_reductionChunks :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => reductionChunks p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair (encList encNat) encNat)) := by
  let encE := encPair encUnary encUnary
  have hes := snd encUnary (encList encE)
  exact poly_congr (fun _ => rfl)
    (poly_append (poly_append (poly_append computableInPolyTime_chunksP
      (computableInPolyTime_chunksQ.comp hes)) computableInPolyTime_chunksR)
      (computableInPolyTime_chunksS.comp hes))

private theorem computableInPolyTime_reductionWordRaw :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => reductionWordRaw p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) (encList encNat) := by
  let encE := encPair encUnary encUnary
  let encIn := encPair encUnary (encList encE)
  let encC := encPair (encList encNat) encNat
  refine poly_congr (fun _ => rfl) (flatMapWithInput (encA := encC) (encB := encNat)
    computableInPolyTime_reductionChunks ?_)
  have hc1 := (fst (encList encNat) encNat).comp (snd encIn encC)
  have hc2 := (snd (encList encNat) encNat).comp (snd encIn encC)
  exact poly_append hc1 (poly_list1 hc2)

/-- `vertexCoverToOptLE` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToOptLE :
    ComputableInPolyTime vertexCoverToOptLE encVertexCoverInstance encOptLEInstance := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime id'
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    poly_congr (fun _ => by simp only [Function.comp_apply])
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    poly_congr (fun _ => by simp only [Function.comp_apply]) ((length encNat).comp hV)
  have hes : ComputableInPolyTime (fun x : VertexCoverInstance => normEdgesOfGraph x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    poly_congr (fun _ => by simp only [Function.comp_apply])
      (computableInPolyTime_normEdgesOfGraph.comp hG)
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance => (normEdgesOfGraph x.graph).length)
      encVertexCoverInstance encUnary :=
    poly_congr (fun _ => by simp only [Function.comp_apply])
      ((length (encPair encUnary encUnary)).comp hes)
  have hn_bin :
      ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    poly_congr (fun _ => by simp only [Function.comp_apply]) (unary_to_binary.comp hn)
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    binary_le' hk hn_bin
  have hword : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        reductionWordRaw x.graph.distinctVertices.length (normEdgesOfGraph x.graph))
      encVertexCoverInstance (encList encNat) :=
    poly_congr (fun _ => by simp only [Function.comp_apply])
      (computableInPolyTime_reductionWordRaw.comp (hn.prod hes))
  have hbase : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        13 * x.graph.distinctVertices.length + 22 * (normEdgesOfGraph x.graph).length)
      encVertexCoverInstance encUnary :=
    unary_add' (unary_mul' (const 13) hn) (unary_mul' (const 22) hm)
  have hbase_bin : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        13 * x.graph.distinctVertices.length + 22 * (normEdgesOfGraph x.graph).length)
      encVertexCoverInstance encNat :=
    poly_congr (fun _ => by simp only [Function.comp_apply]) (unary_to_binary.comp hbase)
  have hbound : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        13 * x.graph.distinctVertices.length + 22 * (normEdgesOfGraph x.graph).length + x.k)
      encVertexCoverInstance encNat :=
    binary_add' hbase_bin hk
  have hthen : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        OptLEInstance.mk
          (reductionWordRaw x.graph.distinctVertices.length (normEdgesOfGraph x.graph))
          (13 * x.graph.distinctVertices.length + 22 * (normEdgesOfGraph x.graph).length + x.k))
      encVertexCoverInstance encOptLEInstance :=
    computableInPolyTime_optLEMk hword hbound
  exact poly_congr (fun x => rfl) (hcond.ite' hthen (const (OptLEInstance.mk [0] 0)))

/-! ### NP-Hardness and NP-Completeness (`Theorem 3`) -/

/-- `Cslib.Complexity.VertexCover` reduces in polynomial time to `OptLE`. -/
theorem polyTimeReducible_vertexCover_optLE :
    PolyTimeReducible encVertexCoverInstance encOptLEInstance VertexCover OptLE :=
  ⟨vertexCoverToOptLE, computableInPolyTime_vertexCoverToOptLE,
    fun x => (vertexCoverToOptLE_mem_iff x).symm⟩

/-- `OptLE` is NP-hard (`arXiv:2302.02586`, Section 3). -/
theorem OptLE_npHard : NPHard encOptLEInstance OptLE :=
  VertexCover_npComplete.2.trans polyTimeReducible_vertexCover_optLE

/-- **`Theorem 3` (`arXiv:2302.02586`, Section 3)**:
The optimal LZ-End parsing decision problem `OptLE` is NP-complete. -/
theorem OptLE_npComplete : NPComplete encOptLEInstance OptLE :=
  ⟨OptLE_mem_NP, OptLE_npHard⟩

/-! ### Concrete Non-Degenerate Reduction Witnesses (`K_3`) -/

/-- Complete graph `K_3` encoded as a `Cslib.Complexity.Graph` (matching Figure 2). -/
def fig2VCGraph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

/-- `(K_3, 2)` is a yes-instance of `Cslib.Complexity.VertexCover`. -/
theorem fig2VC_yes : (⟨fig2VCGraph, 2⟩ : VertexCoverInstance) ∈ VertexCover := by
  rw [mem_VertexCover_iff_mk]
  refine ⟨{0, 2}, by decide, ?_, by decide⟩
  intro u hu v hv hadj
  rw [Graph.toSimpleGraph_adj] at hadj
  simp only [fig2VCGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv hadj
  rcases hadj.2 with h | h <;> rcases h with h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

/-- `(K_3, 1)` is a no-instance of `Cslib.Complexity.VertexCover`. -/
theorem fig2VC_no : (⟨fig2VCGraph, 1⟩ : VertexCoverInstance) ∉ VertexCover := by
  rw [mem_VertexCover_iff_mk]
  rintro ⟨S, _, hS, hcard⟩
  have h01 : 0 ∈ S ∨ 1 ∈ S :=
    hS 0 (by decide) 1 (by decide) (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩)
  have h12 : 1 ∈ S ∨ 2 ∈ S :=
    hS 1 (by decide) 2 (by decide) (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩)
  have h02 : 0 ∈ S ∨ 2 ∈ S :=
    hS 0 (by decide) 2 (by decide) (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩)
  have h2_le : ∀ a b : ℕ, a ≠ b → a ∈ S → b ∈ S → 2 ≤ S.card := fun a b hne ha hb => by
    have hsub : ({a, b} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  rcases h01 with h0 | h1
  · rcases h12 with h1 | h2
    · exact absurd (h2_le 0 1 (by decide) h0 h1) (by omega)
    · exact absurd (h2_le 0 2 (by decide) h0 h2) (by omega)
  · rcases h02 with h0 | h2
    · exact absurd (h2_le 0 1 (by decide) h0 h1) (by omega)
    · exact absurd (h2_le 1 2 (by decide) h1 h2) (by omega)

/-- Concrete yes-instance witness for `vertexCoverToOptLE` on `(K_3, 2)`. -/
theorem vertexCoverToOptLE_fig2_yes : vertexCoverToOptLE ⟨fig2VCGraph, 2⟩ ∈ OptLE :=
  (vertexCoverToOptLE_mem_iff ⟨fig2VCGraph, 2⟩).mpr fig2VC_yes

/-- Concrete no-instance witness for `vertexCoverToOptLE` on `(K_3, 1)`. -/
theorem vertexCoverToOptLE_fig2_no : vertexCoverToOptLE ⟨fig2VCGraph, 1⟩ ∉ OptLE := by
  rw [vertexCoverToOptLE_mem_iff]
  exact fig2VC_no

end Papers.arxiv_2302_02586
